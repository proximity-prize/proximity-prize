import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402LocalMoments B6407TotalDegree B6407GradedShear
open B6401FactorBound (G_val)
open B6407HomogeneousShear (cut)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

namespace B6430StrongFourthGates
theorem moments_eq_affineMoments (w s n:ℕ):
    moments w s n =
      (affineMoments w s n n 0,affineMoments w s n n 1,
        affineMoments w s n n 3,affineMoments w s n n 4):=by
  have hterm: ∀ d∈Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
          affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
    intro d hd
    have hlt:d < n:=Finset.mem_range.mp hd
    have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw:diagonalWidth s n d=gradeCount s d:=by
      simp [diagonalWidth,gradeCount,hcut]
    have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
      simp [diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
        Nat.mul_comm]
    simp [momentsAt,affineMomentAt,hdw,hch]
  have h1:(moments w s n).1=affineMoments w s n n 0:=by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  ext <;> assumption

theorem charge_gap_identity {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
    (kcap: ∀ i,f.k i≤3) (Az:Finset I):
    (f.WF:ℤ) - 1048574 - (∑ i∈Az,(B6402ResidualGap.charge (f.k i):ℤ)) =
      G_val f.WF f.k Az:=by
  have hterm (i:I):(B6402ResidualGap.charge (f.k i):ℤ) =
      (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
      (if f.k i=2 then 3 else 0)+(if 3≤f.k i then 5 else 0):=by
    have hk:=kcap i
    interval_cases h:f.k i <;> simp [B6402ResidualGap.charge]
  have hsum:(∑ i∈Az,(B6402ResidualGap.charge (f.k i):ℤ)) =
      -((Az.filter fun i=> f.k i=0).card:ℤ)+((Az.filter fun i=> f.k i=1).card:ℤ) +
      3*((Az.filter fun i=> f.k i=2).card:ℤ)+5*((Az.filter fun i=> 3≤f.k i).card:ℤ):=by
    simp only [hterm,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1:ℕ):ℤ)=1048574 by decide]
  ring


end B6430StrongFourthGates
namespace B6407NativeLabelAssembly
theorem small_payment47 {u₀ u₁:I→ K} {q:ℕ} {S:Finset K}
    {P:K→ K[X]} {Az:K→ Finset I} {cap:ℕ} (h:S.card≤ cap):
    FamilyPayment u₀ u₁ q S P Az cap:=by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,
    fun i=> Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩

theorem combine47 {u₀ u₁:I→ K} {q:ℕ} {S V:Finset K}
    {P:K→ K[X]} {Az:K→ Finset I} {b c:ℕ}
    (sub:V ⊆ S)
    (a:FamilyPayment u₀ u₁ q V P Az b) (d:FamilyPayment u₀ u₁ q (S \ V) P Az c):
    FamilyPayment u₀ u₁ q S P Az (b+c):=by
  classical
  obtain ⟨E,m,H,f,u,v,t,x⟩:=a
  obtain ⟨F,n,J,g,U,Vv,T,Xb⟩:=d
  refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
    · rw [Fin.append_left]
      exact (u k).trans sub
    · rw [Fin.append_right]
      exact (U k).trans Finset.sdiff_subset
  · intro z hz
    by_cases h:z∈V
    · rcases Finset.mem_union.mp (v h) with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
      obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Fin.castAdd n i,Finset.mem_univ _,by rw [Fin.append_left];exact hi⟩)
    · rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
      obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Fin.natAdd m i,Finset.mem_univ _,by rw [Fin.append_right];exact hi⟩)
  · intro i
    refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
    · rw [Fin.append_left,Fin.append_left]
      exact t k
    · rw [Fin.append_right,Fin.append_right]
      exact T k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    have h:=Finset.card_union_le E F
    omega


end B6407NativeLabelAssembly
end ProximityPrize.SubmissionBinaryLower
