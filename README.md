[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/aec/build.yml?label=Lean%204)](https://github.com/catskillsresearch/aec/actions/workflows/build.yml)

[Palomar registration: theorem scope, proof deviations, and preflight](PALOMAR_PREFLIGHT.md)


## Source

`source/eventual.pdf` is the OpenAI preprint "Eventual categoricity for abstract elementary classes" (September 24, 2026), from https://raw.githubusercontent.com/openai/math/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf (openai/math commit 1581d4cb).

openai/math's own Lean scope note for that family of papers ([lean/docs/240.md](https://github.com/openai/math/blob/main/lean/docs/240.md)) formalizes only the companion CH-obstruction paper and states "the separate eventual-categoricity theorem [is] not included."

The formalization's reference text (the gold copy) is the author's original LaTeX source, in particular the per-section files `source/openai-tex/build/sections/01-introduction.tex` through `14-cardinal-transfer.tex` (openai/math commit 1581d4cb). `source/eventual.pdf` is the compiled preprint. `AEC/SectionN/text.md` and the generated `aec.tex` are only convenience copies; where they disagree with the author's .tex, the .tex governs. The old OCR conversion `eventual.md` has been removed.
