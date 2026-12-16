import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbTransfer47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbSix47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

namespace Pen
variable {b : Batch g p i} (l : Pen b)

private theorem one_scale49 (i:K→+*F) (x:F) {U V:K[X]} (un:U≠0) (vn:V≠0)
    (low:v4 i x U≤ v4 i x V) :
    ∃R:K[X],R≠0 ∧ v4 i x R=0 ∧ U^2∣V^2*R := by
  obtain ⟨g,a,b,gn,cp,he,hf⟩:=Span47.split_pair (A:=U) (B:=V) (Or.inl un)
  have an := right_ne_zero_of_mul (he ▸ un : g*a≠0)
  have bn := right_ne_zero_of_mul (hf ▸ vn : g*b≠0)
  rw [he,hf,vmul i x gn an,vmul i x gn bn] at low
  have au : v4 i x a=0 := by
    by_contra h
    have := vnn i x a
    have ar := (vroot i x an).mp (by omega)
    have br := (vroot i x bn).mp (by omega)
    obtain ⟨s,t,e⟩:=cp
    have c := congrArg (fun p:K[X] => (p.map i).eval x) e
    simp [ar,br] at c
  refine ⟨a^2,pow_ne_zero _ an,by rw [vpow i x an,au,mul_zero],b^2,?_⟩
  rw [he,hf]
  ring

theorem scale49 (i:K→+*F) (x:F) (L:Fin 6→ K[X])
    (ln:∀j,L j≠0) (le:∀j,v4 i x (L j)≤ v4 i x (L 0)) :
    ∃R:K[X],R≠0 ∧ v4 i x R=0 ∧ ∀j,L j^2∣L 0^2*R := by
  choose r rn rv rd using fun j => one_scale49 i x (ln j) (ln 0) (le j)
  let R:=∏j,r j
  have n:R≠0 := Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
  have h : ∀u:Finset (Fin 6), v4 i x (∏j∈u,r j)=0 := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact vunit i x (by simp)
    | @insert a u ha ih =>
      have u0 : (∏j∈u,r j)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
      rw [Finset.prod_insert ha,vmul i x (rn a) u0,ih,rv,zero_add]
  refine ⟨R,n,h Finset.univ,fun j => (rd j).trans (mul_dvd_mul_left _ ?_)⟩
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

theorem choose_six49 (U:Finset K) (card:U.card=100) (cost val:K→ℤ) (nn:∀y,0≤ cost y) :
    ∃w:Fin 6→ K,Function.Injective w ∧ (∀j,w j∈U) ∧ (∀j,val (w j)≤ val (w 0)) ∧
      95*cost (w 0)≤∑y∈U,cost y := by
  let total:=∑y∈U,cost y
  let A:=U.filter (fun y=>95*cost y≤ total)
  have sub : A⊆U := Finset.filter_subset _ _
  have bound : 6≤ A.card := by
    by_contra! h
    have sz : 95≤(U\A).card := by rw [Finset.card_sdiff_of_subset sub];omega
    have zn : 0≤ total := Finset.sum_nonneg fun y _=>nn y
    have pos := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz) zn
    have add := Finset.sum_le_sum (s:=U\A) (f:=fun _=>total+1) (g:=fun y=>95*cost y) (by
      intro y hy
      obtain ⟨u,n⟩:=Finset.mem_sdiff.mp hy
      have ne : ¬95*cost y≤ total := fun g=>n (Finset.mem_filter.mpr ⟨u,g⟩)
      omega)
    have rest : (∑y∈U\A,cost y)≤ total := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun y _ _=>nn y)
    rw [←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_add,mul_one] at add
    norm_num at pos
    omega
  have sz : Fintype.card (Fin 6)≤ Fintype.card ↥A := by simpa using bound
  obtain ⟨j⟩:=Function.Embedding.nonempty_of_card_le sz
  obtain ⟨k,_,maxv⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 6))
    (fun z=>val (j z).val) Finset.univ_nonempty
  let w (a:Fin 6) := (j (Equiv.swap 0 k a)).val
  have e : w 0=(j k).val := by simp [w]
  refine ⟨w,Subtype.val_injective.comp (j.injective.comp (Equiv.swap (0:Fin 6) k).injective),
    fun a=>sub (j (Equiv.swap 0 k a)).prop,?_,?_⟩
  · intro a;rw [e];exact maxv _ (Finset.mem_univ _)
  · rw [e];exact (Finset.mem_filter.mp (j k).prop).2

end Pen
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
