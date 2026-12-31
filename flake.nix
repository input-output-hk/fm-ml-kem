{
  description = "Portable libcrux ML-KEM and SHA-3 extraction for Lean";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b3d51a0365f6695e7dd5cdf3e180604530ed33b4";
    rust-overlay = {
      url = "github:oxalica/rust-overlay/b32685dd7c5a965aa8273adb7ddaf7f5b40d0faa";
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
      rust = pkgs.rust-bin.nightly."2026-08-18".minimal;
      lean = import ./nix/lean.nix {
        inherit pkgs;
        version = pkgs.lib.removePrefix "leanprover/lean4:v" (pkgs.lib.removeSuffix "\n" (builtins.readFile ./lean-toolchain));
      };

      # The release bundles Aeneas 74a460a with Charon a1d98905 and its driver.
      tools = pkgs.stdenvNoCC.mkDerivation {
        name = "aeneas-74a460a";
        src = pkgs.fetchurl {
          url = "https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.08.22-74a460a/aeneas-linux-x86_64.tar.gz";
          sha256 = "c8ccbdff2b2f3d47d8cc1e8b023b6f7429e00fd0e34d58da527fc2f74747c2f0";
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
        aeneasRelease = tools.src;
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
