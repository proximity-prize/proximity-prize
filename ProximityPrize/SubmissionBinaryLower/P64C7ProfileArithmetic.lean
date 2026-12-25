import ProximityPrize.SubmissionBinaryLower.P64GSGeneric
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
namespace P64Aux
open Polynomial BCHKSSubstitutionVanish P64LineOrder P64Cofactor P64GS P64Light
lemma two_mul_sum_range_sub (φ:ℕ):2 * ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1):=by
 induction φ with
 | zero=> simp
 | succ φ ih=>
   rw[Finset.sum_range_succ,Finset.sum_congr rfl (g:=fun t=> (φ-t)+1)
    (fun t ht=> by rw[Finset.mem_range] at ht;omega),Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
   nlinarith [ih]
lemma sum_range_sub (φ:ℕ): ∑ t∈Finset.range φ,(φ-t)=φ*(φ+1)/2:=by
 rw[← two_mul_sum_range_sub,Nat.mul_div_cancel_left _ (by norm_num)]
lemma card_conIndex_le (p:GSParams):
  Fintype.card (ConIndex p)≤p.DZ * ∑ i:Fin p.n,p.m i*(p.m i+1)/2:=by
 rw[card_conIndex,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 rw[← sum_range_sub,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _=> ?_
 rw[mul_comm p.DZ]
 exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
def auxParams (φ:Fin 2097152→ℕ) (W q:ℕ) (hφ: ∀ i,φ i≤q+W/1048575)
  (hq:1≤q):GSParams where
 n:=2097152
 k:=1048575
 m:=φ
 DX:=W+1
 DY:=W/1048575+1
 DZ:=q+W/1048575
 hmDZ:=hφ
 hDYDZ:=by omega
 hDZpos:=by omega
lemma card_var_ge (φ:Fin 2097152→ℕ) (W q:ℕ) (hφ: ∀ i,φ i≤q+W/1048575)
  (hq:1≤q):q*P64Surf.Mbox W≤Fintype.card (VarIndex (auxParams φ W q hφ hq)):=by
 rw[card_varIndex]
 change q*P64Surf.Mbox W ≤ ∑ j∈Finset.range (W/1048575+1),
  (W+1-1048575*j)*(q+W/1048575-j)
 unfold P64Surf.Mbox
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun j hj=> ?_
 rw[Finset.mem_range] at hj
 have hjW:j*1048575≤W:=(Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
 rw[show W-1048575*j+1=W+1-1048575*j by omega,mul_comm]
 exact Nat.mul_le_mul_left _ (by omega)
lemma sub_cast_ge (x y:ℕ):(x:ℤ)-1-y≤((x-1-y:ℕ):ℤ):=by omega
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
local notation "yzd" => P64Caps.YZ.yzSupportDegree
end P64Aux
namespace P64C7ProfileArithmetic
theorem twice_mbox (W:ℕ):
  2*(P64Surf.Mbox W:ℤ) =
   ((W/1048575:ℕ)+1:ℤ)*(2*W+2-1048575*(W/1048575:ℕ)):=by
 let J:=W/1048575
 have hj:1048575*J≤W:=by simpa [J,Nat.mul_comm] using Nat.div_mul_le_self W 1048575
 have ht: ∀ j∈Finset.range (J+1),((W-1048575*j+1:ℕ):ℤ) =
   (W:ℤ)+1-1048575*j:=by
  intro j hmem
  have hj':1048575*j≤W:=
   (Nat.mul_le_mul_left _ (by have:=Finset.mem_range.mp hmem;omega)).trans hj
  rw[Nat.cast_add,Nat.cast_sub hj']
  push_cast
  ring
 have he:(P64Surf.Mbox W:ℤ) = ∑ j∈Finset.range (J+1),((W:ℤ)+1-1048575*j):=by
  unfold P64Surf.Mbox
  rw[Nat.cast_sum]
  exact Finset.sum_congr rfl ht
 have hs:=P64Interp.six_mul_sum_range 1 0 ((W:ℤ)+1) 1048575 (J+1)
 simp only[zero_mul,sub_zero,one_mul,Nat.cast_add,Nat.cast_one] at hs
 change 2*(P64Surf.Mbox W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J)
 rw[he]
 nlinarith only[hs]
theorem mbox_quadratic_lower (W:ℕ):
  (W:ℤ)^2+1048577*W≤2097150*(P64Surf.Mbox W:ℤ):=by
 let J:=W/1048575
 let r:=W % 1048575
 have he:(W:ℤ)=1048575*J+r:=by
  exact_mod_cast (Nat.div_add_mod W 1048575).symm
 have hr:(r:ℤ)<1048575:=by exact_mod_cast Nat.mod_lt W (by norm_num:0<1048575)
 have hp:(0:ℤ)≤(1048575-r)*(r+2):=mul_nonneg (by omega) (by positivity)
 have hs:=twice_mbox W
 change 2*(P64Surf.Mbox W:ℤ)=((J:ℤ)+1)*(2*W+2-1048575*J) at hs
 rw[he] at hs ⊢
 nlinarith only[hs,hp]
theorem con_term (μ:ℕ):
  (((4*μ-1)*(4*μ-1+1)/2:ℕ):ℤ)=8*(μ:ℤ)^2-2*μ:=by
 by_cases hμ:μ=0
 ·simp[hμ]
 have hsub:1≤4*μ:=by omega
 have he:(4*μ-1)*(4*μ-1+1)/2=2*μ*(4*μ-1):=by
  rw[Nat.sub_add_cancel hsub]
  calc
   _=(2*μ*(4*μ-1))*2/2:=by congr 1;ring
   _=_:=Nat.mul_div_cancel _ (by norm_num)
 rw[he]
 push_cast
 rw[Nat.cast_sub hsub]
 push_cast
 ring
