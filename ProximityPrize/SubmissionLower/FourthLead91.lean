import ProximityPrize.SubmissionLower.CutAxis97
import ProximityPrize.SubmissionLower.Proof04Ranks
namespace Koala6979.Proof04
variable [regime97:ContactRegime87]
noncomputable section
open Part23
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
def L91 (p q r x : Caps 2) : ℝ :=
    36*(p 1:ℝ)*q 1*r 1*(x 0:ℝ) +
    (36*((p 0:ℝ)*q 1*r 1+(p 1:ℝ)*q 0*r 1+(p 1:ℝ)*q 1*r 0)-
      66*(p 1:ℝ)*q 1*r 1)*(x 1:ℝ)
def lead91 (b j : ℕ) : ℝ :=
  let v : Caps 2 := ![b-1,j-2]
  let p : Caps 2 := ![b-1,j-3]
  let q : Caps 2 := ![b,j]
  let r : Caps 2 := ![twistCap97 0,twistCap97 1]
  let A : Caps 2 := ![b-2,j-6]
  18*L91 v q r v+36*L91 p q r v-18*L91 p q r ![1,4]-9*L91 p q r A

def correction (b j : ℕ) : ℝ :=
  L91 ![b-1,j-3] ![b,j] ![twistCap97 0,twistCap97 1] ![b-2,j-6]/432

private theorem cmp91 (v a b c:Caps 3) (A B : Form 3) (h0:0≤B v) (h1:B v≤A v) :
    combine₅ (q₅ v a b c) A B =
      (60*q₅ v a b c A B - 25*q₅ v a b c B B) / 34560 := by
  have vanish (D : Form 3) (hd:D v≤0) : q₅ v a b c D D=0 := by
    simp [q₅,max_eq_right hd]
  unfold combine₅
  rw [vanish (B-A),vanish (B-2 • A),vanish (B-3 • A),vanish (B-4 • A)]
  · ring
  all_goals
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]
    linarith

theorem lead_eq91 {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) :
    2 / 6^5 * lead91 b j =
      pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) twistCap97 - correction b j := by
  have e0 : 0 ≤ (axis 1 : Form 3) (graphDirection b j) := by
    simp [axis,graphDirection]
  have e1 : (axis 1 : Form 3) (graphDirection b j) ≤ axis 0 (graphDirection b j) := by
    simp [axis,graphDirection]; omega
  have e2 : 0 ≤ (axis 1-4 • axis 2 : Form 3) (graphDirection b j) := by
    norm_num [axis,graphDirection,AddMonoidHom.smul_apply,nsmul_eq_mul]
    omega
  have e3 : (axis 1-4 • axis 2 : Form 3) (graphDirection b j) ≤
      (axis 0-axis 2 : Form 3) (graphDirection b j) := by
    norm_num [axis,graphDirection,AddMonoidHom.smul_apply,nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 2≤j),Nat.cast_sub (by omega : 1≤b)]
    push_cast
    have : (j:ℝ)≤b+1 := by exact_mod_cast hjb
    linarith
  unfold pol5Third subtractLast
  rw [cmp91 _ _ _ _ _ _ e0 e1,cmp91 _ _ _ _ _ _ e2 e3]
  simp only [q₅,max_eq_left e0,max_eq_left e2]
  norm_num [lead91,L91,correction,axis,graphDirection,firstCap,graphCap,twistCap97,capAt97,
    AddMonoidHom.smul_apply,nsmul_eq_mul,Nat.cast_sub (by omega:1≤b),
    Nat.cast_sub (by omega:2≤b), Nat.cast_sub (by omega:2≤j),
    Nat.cast_sub (by omega:3≤j),Nat.cast_sub (by omega:6≤j)]
  ring
end
end Koala6979.Proof04
