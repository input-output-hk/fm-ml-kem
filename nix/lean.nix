{ pkgs, version }:

pkgs.stdenvNoCC.mkDerivation {
  pname = "lean";
  inherit version;
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
    sha256 = "dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1";
  };
  nativeBuildInputs = [ pkgs.zstd pkgs.patchelf ];
  dontUnpack = true;
  dontFixup = true;
  installPhase = ''
    mkdir -p "$out"
    # Only the Lean interpreter, Lake and the checker are needed here.
    tar -xf "$src" -C "$out" --strip-components=1 \
      lean-${version}-linux/{bin/{lean,lake,leanir,leanchecker,leantar},lib/lean,src/lean,share,LICENSE,LICENSES}
    for tool in lean lake leanchecker leanir; do
      patchelf --set-interpreter "${pkgs.stdenv.cc.bintools.dynamicLinker}" "$out/bin/$tool"
    done
    "$out/bin/lean" --version
    "$out/bin/lake" --version
  '';
}
