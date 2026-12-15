{ pkgs, version }:

pkgs.stdenvNoCC.mkDerivation {
  pname = "lean";
  inherit version;
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
    sha256 = "07a633cc8d9151cbc08825ea4cdda50d4b02a2c9cb852c0131b13046f49cad7f";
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
