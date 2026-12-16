# Building the manuscript and supplements

- [Main manuscript](main.pdf) and [TeX source](main.tex).
- [Dimension four](dimension-four.pdf) and [TeX source](dimension-four.tex):
  a box-integral proof of the known common-kernel incidence used by Lee.
- [Dimension five](dimension-five.pdf) and [TeX source](dimension-five.tex):
  the analytic proof used by the formalization; it does not rely on the
  projective-bundle proof presented in the main manuscript.

## Build all three documents

Run the following commands in this directory in a fresh copy. The supplied
PDFs were typeset with Tectonic 0.17.0, using its XeTeX engine and integrated
BibTeX support. The output directory keeps the originals intact.

```sh
set -e
mkdir -p build
export SOURCE_DATE_EPOCH=1797379200
for document in main dimension-four dimension-five
do
  tectonic --untrusted --outdir build "$document.tex"
done
```

Tectonic may download public TeX resources on the first run. For an offline
build, add `--only-cached` with a populated cache or supply a local bundle
with `--bundle`. The checked build used cached TeX resources and the
[AMSFonts distribution](https://ctan.org/pkg/amsfonts) for the Computer
Modern and AMS symbol fonts. Text is set in Latin Modern. The timestamp
fixes the PDF creation date. Font and bundle revisions can affect line
breaks and PDF hashes.

The [paper-to-Lean map](LEAN-CORRESPONDENCE.md) identifies the theorem
and its dimension-specific proof paths. Typesetting is independent of
the proof checker and the arithmetic scripts. For the scope of the
licenses, see [LICENSE.md](../LICENSE.md).
