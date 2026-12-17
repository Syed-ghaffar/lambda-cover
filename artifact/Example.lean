import Input

/- Independent executable comparison with the sequence emitted by reduction.py.
   Two variables, domain {0,1}, allowed pairs (1,1) and (0,0), in that order. -/
namespace EqualCover

def exampleTable : Input where
  r := 2
  q := 1
  n := 2
  m := 2
  N := by decide
  M := by decide
  last _ := 1
  endpoint _ b := if b then 1 else 0
  lookup _ j _ := if j=0 then 1 else 0
  length_ok := by intro _ _; decide
  end_ok := by intro _ _ b; cases b <;> decide
  cell_ok := by intro _ _ j _ _; split <;> omega

def codes (T : Block) := (List.range T.size.toNat).map (fun (i : Nat) => T.val (Int.ofNat i))

#eval exampleTable.table.W+1
#eval exampleTable.table.budget
#eval codes exampleTable.table.text

end EqualCover
