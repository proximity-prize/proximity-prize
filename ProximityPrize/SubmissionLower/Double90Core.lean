import ProximityPrize.SubmissionLower.Link09Rank24Base
/-! Pair two independent filtration cuts. A simultaneous relation in their
truncated target spaces recovers multiplicities missed by either cut alone. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6978.Jet4.Row4Bank24000.Double90
noncomputable section
open K1_13 K1_13_2 K1_13_2_2 MvPolynomial
open Contact83AnchorPivot82180 (poly src3 src6 spec3 spec6 mon)

abbrev a : JetPoly := MvPolynomial.X 0
abbrev b : JetPoly := MvPolynomial.X 1
abbrev c : JetPoly := MvPolynomial.X 2
abbrev f : JetPoly := MvPolynomial.X 3
def P : JetPoly := a*b - b*b + a*c
def Q : JetPoly := a*a*c-2*(a*b*c)-a*b*b+b*b*b+a*a*f
def rev (w:Fin 4 → ℕ) (i:Fin 4) := 3-w i
theorem gradeRev (w:Fin 4 → ℕ) (h:∀ i,w i ≤ 3) (e:JetExp) :
    e.weight w + e.weight (rev w) = 3*e.weight gradeWeight := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,rev,gradeWeight]
  have z (i:Fin 4) : e i * (3-w i) + e i * w i = 3*e i := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (h i),mul_comm]
  have h0:=z 0
  have h1:=z 1
  have h2:=z 2
  have h3:=z 3
  omega

theorem revOld (e:JetExp) :
    e.weight oldWeight + e.weight (rev oldWeight) = 3*e.weight gradeWeight :=
  gradeRev _ (by intro i; fin_cases i <;> decide) e

theorem revDst (e:JetExp) :
    e.weight contactWeight + e.weight (rev contactWeight) = 3*e.weight gradeWeight :=
  gradeRev _ (by intro i; fin_cases i <;> decide) e

theorem powerDegree {g:JetPoly} (w:Fin 4 → ℕ) (hg:g≠0) (n:ℕ) :
    weightedTotalDegree w (g^n) = n*weightedTotalDegree w g:=by
  induction n with
  | zero => simp [weightedTotalDegree,support_one]
  | succ n ih =>
    rw [pow_succ,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ hg) hg,ih,Nat.succ_mul]

theorem keep {d l h t:ℕ} (p:JetPoly)
    (hp:p∈K1_13_1_1.bandSpace d l h t) :
    p∈oldSpace ⟨d,l,h,t,0⟩:=by
  intro e he
  obtain ⟨hd,hl,hh,ht⟩ := hp he
  have eq : e.weight gradeWeight = e.degree := by
    rw [Finsupp.degree_eq_weight_one];rfl
  have eq' : oldWeight = K1_13_1_1.jetIndex := by funext i; fin_cases i <;> rfl
  change (e.weight gradeWeight :ℤ) = d ∧ (l:ℤ)≤e.weight oldWeight ∧
    (e.weight oldWeight:ℤ)≤h ∧ (e 3:ℤ)≤t
  rw [eq,eq',hd]
  exact ⟨rfl,hl,hh,by omega⟩

theorem P_eq : P=poly src3:=by simp [P,a,b,c,poly,src3,mon,zsmul_eq_mul];ring
theorem Q_eq : Q=poly src6:=by simp [Q,a,b,c,f,poly,src6,mon,zsmul_eq_mul];ring
theorem P_old : P∈oldSpace ⟨2,1,2,0,0⟩:=by
  rw [P_eq]
  exact keep (d:=2) (l:=1) (h:=2) (t:=0) _ spec3.band
theorem Q_old : Q∈oldSpace ⟨3,2,3,1,0⟩:=by
  rw [Q_eq]
  exact keep (d:=3) (l:=2) (h:=3) (t:=1) _ spec6.band
theorem P_contact : coordinateChange P ∈ restrictWeightedOrder contactWeight 2:=by
  rw [P_eq]; exact spec3.contact
theorem Q_contact : coordinateChange Q ∈ restrictWeightedOrder contactWeight 3:=by
  rw [Q_eq]; exact spec6.contact

private def u (i : Fin 4) : JetExp := Finsupp.single i 1
private theorem uu (i j : Fin 4) : (MvPolynomial.X i:JetPoly)*MvPolynomial.X j=monomial (u i+u j) 1:=by
  simp [MvPolynomial.X,u,monomial_mul]
private theorem pb : u 1+u 1 ∈ P.support :=by
  have h1 : u 0+u 1 ≠ u 1+u 1 := by
    intro h
    have := congrArg (fun e:JetExp => e 0) h
    simp [u] at this
  have h2 : u 0+u 2 ≠ u 1+u 1 := by
    intro h
    have := congrArg (fun e:JetExp => e 0) h
    simp [u] at this
  rw [mem_support_iff]
  simp [P,a,b,c,uu,coeff_monomial,h1,h2]
private theorem pa : u 0+u 1 ∈ P.support :=by
  have h1 : u 1+u 1 ≠ u 0+u 1 := by
    intro h
    have := congrArg (fun e:JetExp => e 0) h
    simp [u] at this
  have h2 : u 0+u 2 ≠ u 0+u 1 := by
    intro h
    have := congrArg (fun e:JetExp => e 1) h
    simp [u] at this
  rw [mem_support_iff]
  simp [P,a,b,c,uu,coeff_monomial,h1,h2]
private theorem pd : u 2+u 2 ∈ (coordinateChange P).support :=by
  have he : coordinateChange P = a*b+a*c+f*b+f*c-c*c := by
    simp [P,a,b,c,f,coordinateChange,shearImage];ring
  have hz (i j:Fin 4) (hi:i≠2) : u i+u j ≠ u 2+u 2 := by
    intro h
    have := congrArg (fun e:JetExp => e i) h
    simp [u,Finsupp.single_apply,Ne.symm hi] at this
  rw [mem_support_iff,he]
  simp [a,b,c,f,uu,coeff_monomial,hz 0 1 (by decide),hz 0 2 (by decide),
    hz 3 1 (by decide),hz 3 2 (by decide)]

theorem pn : P≠0 := by intro h; have := pb; simp [h] at this
theorem pdn : coordinateChange P≠0 := by intro h; have := pd; simp [h] at this
theorem pLo : 5≤weightedTotalDegree (rev oldWeight) P:=by
  exact le_trans (by simp [u,rev,oldWeight,Finsupp.weight_single])
    (Finset.le_sup (f:=fun e:JetExp => e.weight (rev oldWeight)) pa)
theorem pHi : 2≤weightedTotalDegree oldWeight P:=by
  exact le_trans (by simp [u,oldWeight,Finsupp.weight_single])
    (Finset.le_sup (f:=fun e:JetExp => e.weight oldWeight) pb)
theorem pContact : 4≤weightedTotalDegree (rev contactWeight) (coordinateChange P):=by
  exact le_trans (by simp [u,rev,contactWeight,Finsupp.weight_single])
    (Finset.le_sup (f:=fun e:JetExp => e.weight (rev contactWeight)) pd)
theorem pq : IsRelPrime P Q:=by
  have ha : IsRelPrime a P:=by
    apply (prime_X (R:=Geom) (i:=(0 : Fin 4))).irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨r,h⟩
    have := congrArg (eval (fun i:Fin 4 => if i=1 then (1:Geom) else 0)) h
    simp [P,a,b,c] at this
  intro r hr hr'
  have ht := weightedTotalDegree_le_of_dvd (Pi.single (3 : Fin 4) 1) hr pn
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at ht
  have he : degreeOf 3 P = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun e he => Int.ofNat_le.mp (P_old he).2.2.2
  have hd : pderiv 3 r = 0 := pderiv_eq_zero_of_notMem_vars (fun hr =>
    (mem_vars_iff_degreeOf_ne_zero.mp hr) (Nat.eq_zero_of_le_zero (ht.trans_eq he)))
  have hq : pderiv 3 Q = a^2 := by
    simp [Q,a,b,c,f,pderiv_X,pow_two,show (2:JetPoly)=1+1 by norm_num]
  obtain ⟨v,hv⟩:=hr'
  rw [hv,Derivation.leibniz,hd,smul_zero,add_zero,smul_eq_mul] at hq
  exact (ha.pow_left (m:=2)) (show r∣a^2 from ⟨_,hq.symm⟩) hr
end
end Koala6978.Jet4.Row4Bank24000.Double90

