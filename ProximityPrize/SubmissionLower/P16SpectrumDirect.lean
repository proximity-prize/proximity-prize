import ProximityPrize.SubmissionLower.P17SpectrumGroup

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

/- Compute each geometric progression with the kernel's natural-number
operations. The following definitions are used only to evaluate the rows. -/
namespace Direct

def imin (a b : ℕ) := Nat.sub a (Nat.sub a b)
def imax (a b : ℕ) := Nat.add a (Nat.sub b a)
theorem imin_eq (a b : ℕ) : imin a b = min a b := by
  change a-(a-b) = _
  omega
theorem imax_eq (a b : ℕ) : imax a b = max a b := by
  change a+(b-a) = _
  omega

def power (m : ℕ) := Nat.shiftLeft 1 (Nat.mul 36 m)
def progression (z d n : ℕ) :=
  Nat.div (Nat.sub (power (Nat.add z (Nat.mul d n))) (power z)) (Nat.sub (power d) 1)

def before (n r f u : ℕ) :=
  let l := imin n (Nat.add (imin r (Nat.div u 3)) 1)
  let h := imin n (imax l (Nat.add (imin f (Nat.div (Nat.sub u r) 2)) 1))
  let j := imin n (imax h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (progression 0 4 l)
    (progression (Nat.add r (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (progression (Nat.add (Nat.add f r) (Nat.mul 2 h)) 2 (Nat.sub j h)))
    (progression (Nat.add u j) 1 (Nat.sub n j))
def after (z n r f u : ℕ) :=
  let l := imin n (Nat.add (imin r (Nat.div u 3)) 1)
  let h := imin n (imax l (Nat.add (imin f (Nat.div (Nat.sub u r) 2)) 1))
  let j := imin n (imax h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (progression z 2 l)
    (progression (Nat.add (Nat.add z r) l) 1 (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (power (Nat.add (Nat.add z f) r))))
    (progression (Nat.sub (Nat.add (Nat.add z u) 1) n) 1 (Nat.sub n j))

theorem before_eq (n r f u : ℕ) : before n r f u = up n r f u := by
  simp only [before,imin_eq,imax_eq]
  rfl
theorem after_eq (z n r f u : ℕ) : after z n r f u = back z n r f u := by
  simp only [after,imin_eq,imax_eq]
  rfl

def face (b c s e f t : ℕ) :=
  let r := imin e f
  let k := imin (imin (imin (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) r))
      (imin (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) r)))
    (imin (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) r) 3))
  imin (imin k (imin (Nat.add (Nat.add s f) r)
    (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2)))
    (imin (Nat.add s t) (Nat.add s (Nat.div (Nat.add b t) 2)))

theorem face_eq (b c s e f t : ℕ) :
    face b c s e f t = reduceU b c s e f t := by
  simp only [face,imin_eq]
  rfl

def row (z n b c s e f p : ℕ) :=
  let t := imin (Nat.mul 2 p) (Nat.add p (imin e c))
  let h := imin (Nat.add f (imin e f)) t
  let r := imin (imin e f) (Nat.div h 2)
  let j := Nat.sub h r
  let u := face b c s e f t
  let k := imin n (Nat.add (Nat.div z 2) 1)
  let zz := Nat.add z 1
  Nat.add (before k r j u)
    (Nat.sub (after z (Nat.sub zz k) r j u) (after z (Nat.sub zz n) r j u))

theorem showRow (z n b c s e f p : ℕ) :
    row z n b c s e f p = line z n b c s e f p := by
  simp only [row,imin_eq,before_eq,after_eq,face_eq]
  rfl

open Bevel.Tilt
def group (a w l p R L g : ℕ) :=
  let r := Nat.sub L (Nat.mul 2 g)
  let n := Nat.add (imin (Nat.sub a g) r) 1
  let h := imin g p
  let s := imin R (Nat.sub w g)
  loop (fun d => loop (fun c =>
    let b := Nat.sub (Nat.sub g c) d
    row r n b c (Nat.sub w (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d)))
      (Nat.sub l d) (Nat.sub p (Nat.add c d)) (Nat.sub R (Nat.add c (Nat.mul 2 d))))
     (Nat.add (imin (Nat.sub h d) (Nat.sub s (Nat.mul 2 d))) 1))
     (Nat.add (imin l (imin h (Nat.div s 2))) 1)
theorem group_eq (a w l p R L g : ℕ) :
    group a w l p R L g = slice a w l p R L g := by
  simp only [group,imin_eq,showRow]
  rfl

def eval (a w l p R L : ℕ) := loop (group a w l p R L) (w+1)
theorem eval_eq (a w l p R L : ℕ) : eval a w l p R L = sumOf a w l p R L := by
  unfold eval sumOf
  rw [funext (group_eq a w l p R L)]

end Direct

end Pine71.Contact.Spectrum
end
