# A right 4-Engel element outside the Hirsch–Plotkin radical

## Original statement

Does some group $G$ contain a right 4-Engel element $a$ outside its Hirsch–Plotkin radical?

## Source or original work

A. Abdollahi posed Problem 17.10 in the Kourovka Notebook. The catalog entry is from Bespoke Labs. Abdollahi and Khosravi bound the nilpotency class of the normal closure under additional assumptions.

## Definitions and assumptions

Put $E_0(x,y)=x$ and $E_{n+1}(x,y)=E_n(x,y)^{-1}y^{-1}E_n(x,y)y$. Being right 4-Engel means that $E_4(a,x)=1$ for every $x$ in $G$. The Hirsch–Plotkin radical is the largest normal locally nilpotent subgroup. A group is locally nilpotent if every finite subset generates a nilpotent subgroup.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka problem 17.10 (main)

https://raw.githubusercontent.com/bespokelabsai/conjecture-bench/8d494791ace5894b860585d67ba8e69dbfed6376/problems/extended-catalog/kourovka-notebook/kourovka-main-17-010.json

File SHA-256: 68bfff71f557094adaa105a1f0f1c3906695c50b43959dbe1dd8845d1e59bed9

ConjectureBench, kourovka-main-17-010, statement.text, lines 1 and 2 before the signature

Is there a group containing a right 4-Engel element which does not belong to
the Hirsch–Plotkin radical?
