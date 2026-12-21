module

public import SquareFree.Blocks

@[expose] public section

namespace SquareFreeLists.Orientation
open Packed Pivot

def twice (k : ℕ) : Bool :=
  k == 0 || k == 2 || k == 5 || k == 8 || k == 10 || k == 13 || k == 15 || k == 18

def laneTotal (V i k : ℕ) : ℕ :=
  if k < 22 then
    (if twice k then 2 else 1) * readSlot 16 (23*i+(k+1)) V
  else (1302861 * readSlot 16 (23*i+22) V + 999999) / 1000000

def twiceMask : ℕ := 0xffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff00000000ffff0000ffff

def first (n V : ℕ) := (V >>> 16) &&& broadcast n ((1 <<< 352)-1)

def terminal (n V : ℕ) :=
  let mask := broadcast n 65535
  let x := (V >>> 352) &&& mask
  let y := 89531926179 * x + broadcast n 68719476735
  ((y >>> 36) &&& mask) <<< 352

def total (n V : ℕ) :=
  let x := first n V
  x + (x &&& broadcast n twiceMask) + terminal n V

def alpha (n A : ℕ) := clear n A
def beta (n V A : ℕ) := total n V - alpha n A
def high (n V A : ℕ) := Lanes.vmax 15 (n*23) (alpha n A) (beta n V A)
def old1 (n V A : ℕ) := Lanes.mux 15 (n*23) A (high n V A) (beta n V A)
def old2 (n V A : ℕ) := Lanes.mux 15 (n*23) A (beta n V A) (high n V A)

def valueMask : ℕ := 8191 * (((1 <<< 368)-1) / 65535)
def check (n V A : ℕ) : Bool :=
  ((V &&& broadcast n valueMask) == V) && decide (A < 1 <<< (368*n)) &&
    Lanes.check 15 (n*23) (alpha n A) (total n V)

end SquareFreeLists.Orientation
