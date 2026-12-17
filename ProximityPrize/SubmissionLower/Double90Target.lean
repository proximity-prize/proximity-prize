import ProximityPrize.SubmissionLower.Double90Band
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6978.Jet4.Row4Bank24000.Double90
noncomputable section
open K1_13 K1_13_2 K1_13_2_2 MvPolynomial
open Contact83AnchorPivot82180 (poly src3 src6 spec3 spec6 mon)


private theorem tprod (A B:Flag) {p:JetPoly} {u v:ℕ}
    (hp:p∈oldSpace (attr u v))
    (hdeg:B.degree+2*u+3*v=A.degree)
    (hlo:B.lower+u+2*v=A.lower) (z:targetSpace B):
    weightedTruncation contactWeight A.order.toNat (coordinateChange p * z.val) ∈ targetSpace A:=by
  intro e he
  change e ∈ (weightedTruncation contactWeight A.order.toNat (coordinateChange p * z.val)).support at he
  rw [mem_support_iff,coeff_weightedTruncation] at he
  split at he
  next hcut =>
    obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr he))
    have hg : p.IsWeightedHomogeneous gradeWeight (2*u+3*v):=by
      intro i hi
      have m := (hp (mem_support_iff.mpr hi)).1
      simp only [attr] at m;omega
    have hl : p∈restrictWeightedOrder oldWeight (u+2*v):=by
      intro i hi
      change u+2*v ≤ i.weight oldWeight
      have m := (hp hi).2.1
      simp only [attr] at m;omega
    have h1:=hg.bind₁ shearImage_grade (mem_support_iff.mp hi)
    have h2:=mem_restrictWeightedOrder.mp (bind₁_mem_restrictWeightedOrder shearImage_order hl) i hi
    have h3:=(z.property hj).1
    have h4:=(z.property hj).2.1
    change (↑((i+j).weight gradeWeight):ℤ) = A.degree ∧ A.lower ≤ (↑((i+j).weight oldWeight):ℤ) ∧
      (↑((i+j).weight contactWeight):ℤ) < A.order
    simp only [map_add,Nat.cast_add] at hcut ⊢
    omega
  next => exact (he rfl).elim

abbrev Inputs (F:Flag) (r s:ℕ) := oldSpace (rem F r 0) × oldSpace (rem F 0 s) × targetSpace (rem F r s)
abbrev Targets (F:Flag) (r s:ℕ) := targetSpace (rem F r 0) × targetSpace (rem F 0 s)

def mapPair (F:Flag) (r s:ℕ) : Inputs F r s →ₗ[Geom] Targets F r s where
  toFun z :=
    (⟨flagContact (rem F r 0) z.1 - weightedTruncation contactWeight (rem F r 0).order.toNat
      (coordinateChange (Q^s) * z.2.2.val),
        sub_mem (flagContact_mem_target _ _)
          (tprod _ _ (qPow s) (by simp [rem] <;> ring) (by simp [rem] <;> ring) z.2.2)⟩,
      ⟨flagContact (rem F 0 s) z.2.1 - weightedTruncation contactWeight (rem F 0 s).order.toNat
        (coordinateChange (P^r) * z.2.2.val),
        sub_mem (flagContact_mem_target _ _)
          (tprod _ _ (pPow r) (by simp [rem] <;> ring) (by simp [rem] <;> ring) z.2.2)⟩)
  map_add' x y:=by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,mul_add] <;> abel
  map_smul' t x:=by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [smul_sub]

theorem firstCut {F:Flag} {r s:ℕ} (x:LinearMap.ker (mapPair F r s)) :
    coordinateChange x.val.1.val - coordinateChange (Q^s) * x.val.2.2.val ∈
      restrictWeightedOrder contactWeight (rem F r 0).order.toNat:=by
  apply (weightedTruncation_eq_zero_iff _ _ _).mp
  rw [map_sub]
  exact congrArg (fun z:Targets F r s=>z.1.val) (LinearMap.mem_ker.mp x.property)

theorem secondCut {F:Flag} {r s:ℕ} (x:LinearMap.ker (mapPair F r s)) :
    coordinateChange x.val.2.1.val - coordinateChange (P^r) * x.val.2.2.val ∈
      restrictWeightedOrder contactWeight (rem F 0 s).order.toNat:=by
  apply (weightedTruncation_eq_zero_iff _ _ _).mp
  rw [map_sub]
  exact congrArg (fun z:Targets F r s=>z.2.val) (LinearMap.mem_ker.mp x.property)

theorem dualImage {F:Flag} {r s:ℕ} (x:LinearMap.ker (mapPair F r s)) :
    coordinateChange (P^r*x.val.1.val-Q^s*x.val.2.1.val) ∈
      restrictWeightedOrder contactWeight F.order.toNat:=by
  have hp:coordinateChange (P^r) ∈restrictWeightedOrder contactWeight (r*2):=by
    rw [map_pow];simpa [Nat.mul_comm] using pow_mem_restrictWeightedOrder P_contact r
  have hq:coordinateChange (Q^s) ∈restrictWeightedOrder contactWeight (s*3):=by
    rw [map_pow];simpa [Nat.mul_comm] using pow_mem_restrictWeightedOrder Q_contact s
  have h1:=restrictWeightedOrder_anti contactWeight
    (show F.order.toNat ≤r*2+(rem F r 0).order.toNat by simp only [rem];omega)
    (mul_mem_restrictWeightedOrder hp (firstCut x))
  have h2:=restrictWeightedOrder_anti contactWeight
    (show F.order.toNat ≤s*3+(rem F 0 s).order.toNat by simp only [rem];omega)
    (mul_mem_restrictWeightedOrder hq (secondCut x))
  rw [map_sub,map_mul,map_mul]
  convert sub_mem h1 h2 using 1
  ring

def output (F:Flag) (r s:ℕ) : LinearMap.ker (mapPair F r s) →ₗ[Geom] LinearMap.ker (flagContact F) where
  toFun x := ⟨⟨P^r*x.val.1.val-Q^s*x.val.2.1.val,
    sub_mem (prod_old F (pPow r) x.val.1.property)
      (prod_old F (qPow s) x.val.2.1.property)⟩,LinearMap.mem_ker.mpr
        ((weightedTruncation_eq_zero_iff _ _ _).mpr (dualImage x))⟩
  map_add' x y:=by
    apply Subtype.ext;apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,mul_add]
    abel
  map_smul' t x:=by
    apply Subtype.ext; apply Subtype.ext
    simp [smul_sub]
end
end Koala6978.Jet4.Row4Bank24000.Double90

