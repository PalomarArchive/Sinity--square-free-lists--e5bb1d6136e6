module

public import SquareFree.AlphaCheck0
public import SquareFree.AlphaCheck1
public import SquareFree.AlphaCheck2
public import SquareFree.AlphaCheck3
public import SquareFree.AlphaCheck4
public import SquareFree.AlphaCheck5
public import SquareFree.AlphaCheck6
public import SquareFree.AlphaCheck7
public import SquareFree.AlphaCheck8
public import SquareFree.AlphaCheck9
public import SquareFree.AlphaCheck10
public import SquareFree.AlphaCheck11
public import SquareFree.AlphaCheck12
public import SquareFree.AlphaCheck13
public import SquareFree.AlphaCheck14
public import SquareFree.AlphaCheck15

@[expose] public section

namespace SquareFreeLists.Bank
theorem allAlpha : Pages alphaTest 0 16221 := (pages_join (pages_join (pages_join (pages_join alphaGroup0
  alphaGroup1)
  (pages_join alphaGroup2
  alphaGroup3))
  (pages_join (pages_join alphaGroup4
  alphaGroup5)
  (pages_join alphaGroup6
  alphaGroup7)))
  (pages_join (pages_join (pages_join alphaGroup8
  alphaGroup9)
  (pages_join alphaGroup10
  alphaGroup11))
  (pages_join (pages_join alphaGroup12
  alphaGroup13)
  (pages_join alphaGroup14
  alphaGroup15))))
end SquareFreeLists.Bank
