# The Seven-Inequality Test for Frankl-Complete Four-Set Configurations

For four-element blocks covering seven points, the Vaughan–Morris test is exact through five blocks and first fails at six. The classification agrees with Liu’s catalogue. Priority for the exact transition remains unconfirmed.

[Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)

Run with Python 3.12 and assertions enabled from this directory.

```sh
python verify.py
python verify_boundary.py
```

The first program checks all four- and five-block types. The second checks the smaller cases and the six-block witness. Both use the standard library. The [catalogue](catalogo.csv) lists the types and the [correspondence file](correspondencias.json) records the matches against Liu’s index. HORIZON PRISM receipts cover auxiliary identities. The combinatorial proof uses the exact Python checkers.
