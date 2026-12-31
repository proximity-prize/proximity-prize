import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.FrobeniusPivot

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Census
open scoped Classical
variable{E:Type} [Field E]{a w m:ℕ}{F:MvPolynomial (Fin 4) E}
def gridBox(a w:ℕ):Finset (Fin 4 →₀ ℕ):=
 (flat.region a w).toFinset

theorem gridBox_mem{e:Fin 4 →₀ ℕ}:
  e∈gridBox a w↔e.degree≤a∧Finsupp.weight Fin.val e≤w:=by
 rw[gridBox,Set.mem_toFinset,Box.region,Set.mem_ofPred_eq,
  flat_standard.first,flat_standard.second,←Finsupp.degree_eq_weight_one]

theorem gridBox_frame:F∈flat.frame E a w↔F.support⊆gridBox a w:=by
 rw[Box.frame,mem_restrictSupport_iff,gridBox]
 exact⟨fun hs _ he=>Set.mem_toFinset.mpr (hs he),
  fun hs _ he=>Set.mem_toFinset.mp (hs he)⟩

theorem gridBox_count:(gridBox 144504 63006).card=803480617171045050:=by
 rw[gridBox,Set.toFinset_card]
 change flat.count 144504 63006=_
 have h:=Tests.debitI_eq 144504 63006 0 0
 have h':amt (Tests.debitI 144504 63006 0 0) =
   864*803480617171045050:=by decide+kernel
 rw[h',Layers.debit,if_pos (by decide),Nat.sub_zero,Nat.sub_zero] at h
 omega

private theorem frame_power(hf:F∈flat.frame E a w)(n:ℕ):
  F^n∈flat.frame E (a*n) (w*n):=by
 induction n with
 | zero=>rw[pow_zero,mul_zero,mul_zero];exact flat.one_frame E 0 0
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ,Nat.mul_succ]
  exact flat.frame_mul ih hf

theorem gridBox_pack(hf:F∈flat.frame E a w)(r:Fin 4→Fin m):
  (F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)).support ⊆
  gridBox ((a+4)*m) ((w+6)*m):=by
 let d:=Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)
 have hr:monomial d (1:E)∈flat.frame E (4*m) (6*m):=by
  rw[gridBox_frame,support_monomial,if_neg one_ne_zero,singleton_subset_iff,gridBox_mem,
   Contact.deg_eq]
  have hw:Finsupp.weight Fin.val d=d 1+2*d 2+3*d 3:=Contact.ord_eq d
  rw[hw]
  have he (i:Fin 4):d i< m:=(r i).isLt
  have h₀:=he 0
  have h₁:=he 1
  have h₂:=he 2
  have h₃:=he 3
  omega
 rw[←gridBox_frame,add_mul,add_mul]
 exact flat.frame_mul (frame_power hf m) hr


end Aster71.Layers.Frob
end
