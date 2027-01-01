set_option linter.all false

set_option Elab.async false

/- Each ordinate after the first two is restored from a second difference
   shifted by 1075. The abscissae follow an integer staircase. -/
namespace Aster71.Swell
private def meshTail18 (p q d i y g : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | z :: rest =>
    let h := g + z - 1075
    let v := y + h
    (d * (p * i / q) + (d - 1), v) :: meshTail18 p q d (i+1) v h rest
def mesh18 (p q d y g : Nat) (ds : List Nat) : List (Nat × Nat) :=
  (d * (p / q) + (d - 1), y) ::
  (d * (p * 2 / q) + (d - 1), y + g) :: meshTail18 p q d 3 (y + g) g ds
end Aster71.Swell
