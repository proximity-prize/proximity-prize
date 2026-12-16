import ProximityPrize.SubmissionLower.Double90Core
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6978.Jet4.Row4Bank24000.Double90
noncomputable section
open K1_13 K1_13_2 K1_13_2_2 MvPolynomial
open Contact83AnchorPivot82180 (poly src3 src6 spec3 spec6 mon)

def rem (F:Flag) (r s:ℕ) : Flag :=
  ⟨F.degree - 2*r - 3*s,F.lower - r - 2*s,F.upper - 2*r - 3*s,F.cap - s,
    F.order - 2*r - 3*s⟩
def attr (r s:ℕ) : Flag :=
  ⟨2*r + 3*s,r + 2*s,2*r+3*s,s,2*r+3*s⟩

theorem atPow (r s:ℕ) : P^r * Q^s ∈oldSpace (attr r s):=by
  induction r with
  | zero =>
    induction s with
    | zero =>
      intro e he
      change e ∈ (P ^ 0 * Q ^ 0).support at he
      simp only [pow_zero,mul_one,support_one,Finset.mem_singleton] at he
      subst e
      simp [oldExponents,attr]
    | succ s ih =>
      rw [pow_succ,← mul_assoc]
      intro e he
      obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
      have hi' := ih hi
      have hj' := Q_old hj
      simp only [oldExponents,Set.mem_ofPred_eq,attr,
        map_add,Finsupp.add_apply,Nat.cast_add,Nat.cast_succ] at hi' hj' ⊢
      omega
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    intro e he
    obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
    have hi' := P_old hi
    have hj' := ih hj
    simp only [oldExponents,Set.mem_ofPred_eq,attr,
      map_add,Finsupp.add_apply,Nat.cast_add,Nat.cast_succ] at hi' hj' ⊢
    omega

theorem pPow (r:ℕ) : P^r∈oldSpace (attr r 0):=by simpa using atPow r 0
theorem qPow (s:ℕ) : Q^s∈oldSpace (attr 0 s):=by simpa using atPow 0 s

theorem prod_old (F:Flag) {p q:JetPoly} {r s:ℕ}
    (hp:p∈oldSpace (attr r s)) (hq:q∈oldSpace (rem F r s)):p*q∈oldSpace F:=by
  intro e he
  obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
  have hi' := hp hi
  have hj' := hq hj
  simp only [oldExponents,Set.mem_ofPred_eq,attr,rem,map_add,Finsupp.add_apply,Nat.cast_add] at hi' hj' ⊢
  omega

private theorem component_mul {w:Fin 4 → ℕ} {d:ℕ} {g:JetPoly}
    (h:IsWeightedHomogeneous w g d) (p:JetPoly) (v:ℕ) :
    weightedHomogeneousComponent w (v+d) (g*p) =
      g * weightedHomogeneousComponent w v p := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent,coeff_mul,coeff_mul,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hxy
  rw [coeff_weightedHomogeneousComponent]
  by_cases hx:g.coeff x=0
  · simp [hx]
  · have H:e.weight w = v+d ↔ y.weight w = v:=by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, map_add, h hx, add_comm d, add_right_cancel_iff]
    simp only [H]
    split <;> simp_all

private theorem upper {q : JetPoly} {w:Fin 4→ℕ} {x:ℤ}
    (hq:q ≠ 0) (h:∀ e∈q.support,(e.weight w :ℤ) ≤ x):
    ((weightedTotalDegree w q:ℕ):ℤ) ≤ x:=by
  obtain ⟨v,hv⟩:=Finset.nonempty_iff_ne_empty.mpr (fun z=>hq (support_eq_empty.mp z))
  have h0:=h v hv
  have hle:weightedTotalDegree w q ≤ x.toNat:=Finset.sup_le fun e he=>by
    have:=h e he;omega
  omega

private theorem lower {q : JetPoly} (w:Fin 4→ℕ) {e:JetExp} (h:e∈q.support):
    e.weight w ≤ weightedTotalDegree w q := Finset.le_sup (f:=fun a:JetExp=>a.weight w) h

theorem pQuot (F:Flag) {v:JetPoly} {r s:ℕ} 
    (hv:P^r*v ∈oldSpace (rem F 0 s)) : v∈oldSpace (rem F r s):=by
  intro e he
  have hn : v ≠ 0 := by intro h; simp [h] at he
  have hp := pow_ne_zero r pn
  have hq := mul_ne_zero hp hn
  have hg : (P^r).IsWeightedHomogeneous gradeWeight (2*r):=by
    intro i hi
    have z := (pPow r (mem_support_iff.mpr hi)).1
    simp only [attr] at z;omega
  have gd : (↑(e.weight gradeWeight + 2*r):ℤ) = (rem F 0 s).degree:=by
    by_contra h
    have hzero:weightedHomogeneousComponent gradeWeight (e.weight gradeWeight + 2*r) (P^r*v)=0:=by
      apply weightedHomogeneousComponent_eq_zero'
      intro i hi hi'
      have z:=(hv hi).1
      omega
    rw [component_mul hg] at hzero
    have ht:=congrArg (fun z:JetPoly=>z.coeff e) ((mul_eq_zero.mp hzero).resolve_left hp)
    simp [coeff_weightedHomogeneousComponent] at ht
    exact mem_support_iff.mp he ht
  have hX:=upper (w:=oldWeight) hq (fun i hi => (hv hi).2.2.1)
  have hY:=upper (w:=rev oldWeight) (x:=3*(rem F 0 s).degree-(rem F 0 s).lower) hq
    (fun i hi=>by have zz:=(hv hi).1; have zw:=(hv hi).2.1; have := revOld i; omega)
  rw [weightedTotalDegree_mul _ _ _ hp hn,powerDegree _ pn] at hX hY
  have hZ:=weightedTotalDegree_le_of_dvd (Pi.single (3:Fin 4) 1) (dvd_mul_left v (P^r)) hq
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,degreeOf_eq_sup 3 (P^r*v)] at hZ
  have z:=le_trans (monomial_le_degreeOf 3 he) hZ
  have hu : (((P^r*v).support.sup (fun i => i 3) :ℕ) :ℤ) ≤ (rem F 0 s).cap := by
    obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr (fun z=>hq (support_eq_empty.mp z))
    have hj:=(hv hi).2.2.2
    have hu:(P^r*v).support.sup (fun i=>i 3) ≤ (rem F 0 s).cap.toNat:=Finset.sup_le fun e he=>by
      have:=(hv he).2.2.2;omega
    omega
  have he1:=lower (q:=v) oldWeight he
  have he2:=lower (q:=v) (rev oldWeight) he
  have he3:=revOld e
  have a1:=Nat.mul_le_mul_left r pHi
  have a2:=Nat.mul_le_mul_left r pLo
  simp only [oldExponents,Set.mem_ofPred_eq,rem] at gd hX hY hu ⊢
  omega

theorem noTrunc (F:Flag) {r s:ℕ} {v:JetPoly}
    (h:v∈targetSpace (rem F r s))
    (ht:weightedTruncation contactWeight (rem F 0 s).order.toNat (coordinateChange (P^r)*v)=0):v=0:=by
  by_contra hn
  obtain ⟨e,he⟩:=Finset.nonempty_iff_ne_empty.mpr (fun z=>hn (support_eq_empty.mp z))
  have he':=h he
  have hh : (coordinateChange (P^r)).IsWeightedHomogeneous gradeWeight (2*r):=by
    have hg : (P^r).IsWeightedHomogeneous gradeWeight (2*r):=by
      intro i hi
      have z := (pPow r (mem_support_iff.mpr hi)).1
      simp only [attr] at z;omega
    exact hg.bind₁ shearImage_grade
  have hp : coordinateChange (P^r) ≠0 := by rw [map_pow]; exact pow_ne_zero r pdn
  have hq := mul_ne_zero hp hn
  have hu:=upper (w:=rev contactWeight) (x:=3*(rem F 0 s).degree-(rem F 0 s).order) hq (by
    intro i hi
    have hx:=mem_restrictWeightedOrder.mp ((weightedTruncation_eq_zero_iff _ _ _).mp ht) i hi
    have hz:=revDst i
    obtain ⟨j,hj,k,hk,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hi)
    have ha:=hh (mem_support_iff.mp hj)
    have hb:=(h hk).1
    simp only [map_add,rem] at hx hz hb ⊢
    omega)
  rw [weightedTotalDegree_mul _ _ _ hp hn,map_pow,powerDegree _ pdn] at hu
  have he2:=lower (rev contactWeight) he
  have he3:=revDst e
  have a2:=Nat.mul_le_mul_left r pContact
  simp only [targetExponents,Set.mem_ofPred_eq,rem] at he' hu
  omega
end
end Koala6978.Jet4.Row4Bank24000.Double90

