{
  description = "Portable libcrux ML-KEM and SHA-3 extraction for Lean";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b3d51a0365f6695e7dd5cdf3e180604530ed33b4";
    rust-overlay = {
      url = "github:oxalica/rust-overlay/8771c4aba509d6efb8bf376fd8cb657cce52b013";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    libcrux = {
      url = "github:celabshq/libcrux/5669b5db513996f66559c02ce943b7c7873f1fb2";
      flake = false;
    };
  };

  outputs = { nixpkgs, rust-overlay, libcrux, ... }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; overlays = [ rust-overlay.overlays.default ]; };
      rust = pkgs.rust-bin.nightly."2026-11-25".minimal;
      lean = import ./nix/lean.nix {
        inherit pkgs;
        version = pkgs.lib.removePrefix "leanprover/lean4:v" (pkgs.lib.removeSuffix "\n" (builtins.readFile ./lean-toolchain));
      };

      # The release bundles Aeneas e70d34e with Charon bea3fcc2 and its driver.
      tools = pkgs.stdenvNoCC.mkDerivation {
        name = "aeneas-e70d34e";
        src = pkgs.fetchurl {
          url = "https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.25-e70d34e/aeneas-linux-x86_64.tar.gz";
          sha256 = "502229a28cd1fe4fc271c33c68d1ef92234e277473235d4925d3a2143160bb6a";
        };
        sourceRoot = ".";
        nativeBuildInputs = [ pkgs.autoPatchelfHook ];
        buildInputs = [ rust pkgs.stdenv.cc.cc.lib ];
        installPhase = ''
          install -Dm755 -t "$out/bin" aeneas charon charon-driver
        '';
      };
      verification = import ./nix/verification.nix {
        inherit pkgs lean extract libcrux;
      };
      cargoDeps = pkgs.rustPlatform.importCargoLock {
        lockFile = ./extraction/Cargo.lock;
      };
      extract = pkgs.runCommand "mlkem-extract" {
        nativeBuildInputs = [ pkgs.python3 pkgs.stdenv.cc rust ];
        CHARON_TOOLCHAIN_IS_IN_PATH = "1";
        CARGO_NET_OFFLINE = "true";
      } ''
        export CARGO_HOME="$TMPDIR/cargo"
        mkdir -p "$CARGO_HOME" MLKEM/Models/Libcrux
        substitute ${cargoDeps}/.cargo/config.toml "$CARGO_HOME/config.toml" \
          --replace-fail cargo-vendor-dir "${cargoDeps}"
        mkdir libcrux
        tar -C ${libcrux} -cf - . | tar -C libcrux -xf -
        chmod -R u+w libcrux
        ln -s ${./extraction} extraction
        bash extraction/generate.sh ${tools}/bin/charon ${tools}/bin/aeneas "$TMPDIR/work"
        mkdir -p "$out/MLKEM/Models"
        mv MLKEM/Models/Libcrux "$out/MLKEM/Models/"
      '';
    in {
      packages.${system} = {
        inherit extract;
        default = extract;
      };

      checks.${system} = {
        inherit (verification) formalization;
        extraction = pkgs.runCommand "check-mlkem-extraction" { } ''
          cd ${extract}/MLKEM/Models/Libcrux
          cmp Portable.lean ${./MLKEM/Models/Libcrux/Portable.lean}
          cmp Sha3.lean ${./MLKEM/Models/Libcrux/Sha3.lean}
          touch "$out"
        '';
      };
    };
}
