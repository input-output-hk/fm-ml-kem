{ pkgs, lean, extract, libcrux, aeneasRelease }:
let
  inherit (pkgs) lib;
  manifest = lib.importJSON ../lake-manifest.json;
  hashes = lib.importJSON ./lake-hashes.json;
  nameOf = p: lib.removeSuffix "»" (lib.removePrefix "«" p.name);
  source = p: pkgs.fetchzip {
    url = "${lib.removeSuffix ".git" p.url}/archive/${p.rev}.tar.gz";
    hash = hashes.${nameOf p};
  };

  # Preserve the upstream manifest for Mathlib's cache validation. Lake uses
  # these path overrides instead of cloning repositories during the build.
  overrides = pkgs.writeText "package-overrides.json" (builtins.toJSON {
    inherit (manifest) version;
    packages = map (p: if p.type == "path" then p else {
      inherit (p) name scope inherited configFile manifestFile;
      type = "path";
      dir = ".lake/packages/${nameOf p}" + lib.optionalString (p.subDir != null) "/${p.subDir}";
    }) manifest.packages;
  });

  env = {
    nativeBuildInputs = [ lean pkgs.python3 ];
    LEAN_NUM_THREADS = "4";
  };
  setup = ''
    export HOME="$TMPDIR/home"
    mkdir -p "$HOME" .lake/packages
    cp ${../lakefile.toml} lakefile.toml
    cp ${../lean-toolchain} lean-toolchain
    cp ${../lake-manifest.json} lake-manifest.json
    cp ${overrides} .lake/package-overrides.json
    ${lib.concatMapStringsSep "\n" (p: ''
      python3 -c 'import shutil; shutil.copytree("${source p}", ".lake/packages/${nameOf p}", symlinks=True)'
    '') (builtins.filter (p: p.type == "git") manifest.packages)}
    chmod -R u+w .lake
    lake --no-cache build Cache.Main
    # Lean 4.37 needs the compiled module to interpret the cache CLI.
    echo 'import Cache.Main' > RunCache.lean
  '';

  # Fetch only precompiled dependencies. Never put project proofs in the
  # network-enabled fixed-output derivation.
  mathlibCache = pkgs.runCommand "mathlib-cache" (env // {
    nativeBuildInputs = env.nativeBuildInputs ++ [ pkgs.curl pkgs.cacert ];
    outputHashMode = "recursive";
    outputHash = "sha256-xgbL8rDIMAkteqvCNe1EO1n5uLjPmNZmLbKgxpVJ3aY=";
  }) ''
    ${setup}
    export MATHLIB_CACHE_DIR="$out"
    lake env lean --run RunCache.lean \
      --repo=leanprover-community/mathlib4 get- \
      Mathlib.Probability.Distributions.Uniform \
      Mathlib.Probability.ProbabilityMassFunction.Constructions \
      Mathlib.MeasureTheory.Measure.GiryMonad \
      Mathlib.Analysis.Normed.Group.Tannery \
      Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots \
      Mathlib.Algebra.QuadraticAlgebra.Basic
  '';

  formalization = pkgs.runCommand "mlkem-formalization" env ''
    ${setup}
    export MATHLIB_CACHE_DIR=${mathlibCache}
    lake env lean --run RunCache.lean unpack
    tar -xf ${aeneasRelease} -C .lake/packages/aeneas backends/lean/.lake/build

    # Compile the generated models together with the handwritten proofs.
    tar -C ${../MLKEM} --exclude=Models/Libcrux/Portable.lean \
      --exclude=Models/Libcrux/Sha3.lean -cf - . | tar -xf - --one-top-level=MLKEM
    chmod -R u+w MLKEM
    cp ${extract}/MLKEM/Models/Libcrux/*.lean MLKEM/Models/Libcrux/
    cp ${../MLKEM.lean} MLKEM.lean
    cp -R ${../FIPS203} FIPS203
    cp ${../FIPS203.lean} FIPS203.lean
    mkdir tests
    cp ${../tests}/* tests/
    lake --no-cache build
    lake env lean tests/FIPS203Audit.lean
    python3 tests/fips203_vectors.py ${libcrux}/crates/testing/kats/acvp/mlkem-1_1_0_43 --smoke --jobs 2
    lake env lean tests/Lossless.lean
    python3 tests/keccak.py
    lake env leanchecker -v FIPS203 MLKEM
    touch "$out"
  '';
in { inherit formalization; }
