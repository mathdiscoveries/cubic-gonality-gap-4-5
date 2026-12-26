# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for hughes-cubic-gonality-gap-4-5-draft4. | Sections 1, 2, 3, 4, 7 | 49 s |
| `paper/figures/make_graph_families.py` | Generate Section 2/4 core structures and quantitative verification figure (figures/graph_families.png). | not named in the text | 4 s |
| `paper/figures/make_hero_graphic.py` | Generate Page-1 dedicated 1:1 print-scale wide hero graphic (figures/hero_graphic.png). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and PIL, matplotlib.

Left out, because the drawing script runs but does not write it the same again: `figures/graph_families.out`. No statement of the paper rests on it.

These files belong to the edition 2026-12-17-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `9972afa9385274fec13e215316826449564960725f61495b37025376793e17a5`; of this copy: `91e422785d988ba19ee63e44b680d6e69e0ff1f152f1b2e43ea546657e965118`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `07872a87494879a283d15e82b2278c9173c0468575bf2c07a6023342756a927d`; of this copy: `249f8717e980ba55f8bcf4b45acb784cb7564e30f69a6b36a3e2002d14ab520a`.
