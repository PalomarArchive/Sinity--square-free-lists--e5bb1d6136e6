module

public import SquareFree.AlphaTools
public import SquareFree.AlphaData
public import SquareFree.OrientationDefs

@[expose] public section

namespace SquareFreeLists.Bank
open Packed
noncomputable section

/-- A page stores alpha in bits 0–13, a single pivot at bit 14 and old-edge
orientation flags at bit 15. These two projections are checked separately. -/
def oriented : Reader :=
  blocks (fun j => rawAlpha j &&& Pivot.broadcast 128 (49151 * (((1 <<< 368)-1)/65535)))

def pivot : Reader :=
  blocks (fun j => (rawAlpha j <<< 1) &&& Pivot.broadcast 128 (Pivot.spread 8191))

def pivotAt (i : ℕ) := (row pivot i).log2 / 16
def alpha (s n : ℕ) := Orientation.alpha n (oriented s n)
def higher (s n : ℕ) := Orientation.high n (values s n) (oriented s n)
def needOne (s n : ℕ) := Orientation.old1 n (values s n) (oriented s n)
def needTwo (s n : ℕ) := Orientation.old2 n (values s n) (oriented s n)

def alphaAt (i k : ℕ) := lane (row oriented i) k % 32768
def targetAt (i k : ℕ) := Orientation.laneTotal (row values i) 0 k
def betaAt (i k : ℕ) := targetAt i k - alphaAt i k
def higherAt (i k : ℕ) := max (alphaAt i k) (betaAt i k)
abbrev firstHigh (i k : ℕ) := 32768 ≤ lane (row oriented i) k

theorem oriented_coherent : Coherent oriented := blocks_coherent _
theorem pivot_coherent : Coherent pivot := blocks_coherent _

def alphaTest (b : ℕ) : Bool :=
  let n := pageCount b
  let s := 128*b
  let V := values s n
  Orientation.check n V (oriented s n) && seedTest n V && pivotTest n (pivot s n)

end
end SquareFreeLists.Bank
