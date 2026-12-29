# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for Isolation Lemma extremals. | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_conditioning_gain.py` | Generate layer-one charging and relative conditioning gain figure. | not named in the text | 2 s |
| `paper/figures/make_extremal_spectrum.py` | Generate exhaustive isolating-count spectrum figure for n=4 and n=5 clutters. | not named in the text | 1 s |
| `paper/figures/make_hero_isolation_extremals.py` | Generate wide-banner hero graphical abstract for Isolation Lemma extremals. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-28-v5 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d59288a02056e1f0dc976e55f6b4165cd1496965a8bae774a083c5d1913a8f49`; of this copy: `b79f7bc54087b99a45f2a89058483620f3126cd89081da445aca4e9532c01d56`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
