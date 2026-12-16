import ProximityPrize.SubmissionLower.ScalarRecover
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Koala6978.ScalarRecover
noncomputable section
open i4 PolynomialDifferential Finset MvPolynomial
open apQ (Equation dR T4 ahT bmP)
def target : Source := ⟨1,17,6,3,∅⟩

theorem target_ok : Rz target := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp [target]

abbrev a₁₇ : ℕ := 3744001
abbrev d₁₇ : ℕ := 1053000
abbrev e₁₇ : ℕ := 526500
abbrev shortBand := aFz.GS a₁₇ d₁₇ e₁₇

theorem suff : TaylorExponentSufficient 2 L τ := by
  intro l
  have hl : l.val < 117000 := l.isLt
  unfold τ
  omega

theorem denominator_mem {G : Equation} (hg : ato target G) : T4 G ^ τ ∈ shortBand := by
  have ht : (T4 G).totalDegree ≤ 16 := by
    apply (totalDegree_initialJetSeparant_le center (dR G)).trans
    rw [apQ.cX0]; exact Nat.sub_le_sub_right hg.2.1 1
  have hi : (T4 G ^ τ).weightedTotalDegree Fin.val ≤ d₁₇ :=
    ((weightedTotalDegree_pow_le Fin.val _ _).trans
      (Nat.mul_le_mul_left _ (apQ.gpy hg))).trans (by decide)
  exact aFz.aIz.mpr ⟨((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ht)).trans
    (by decide),hi,apQ.cJR hi⟩

theorem numerator_mem {G : Equation} (hg : ato target G) (l : Fin L) :
    bmP G τ l.val ∈ shortBand := by
  have ht : (bmP G τ l.val).totalDegree ≤ a₁₇ := by
    apply (totalDegree_commonTaylorNumerator_le center (dR G) (suff l)).trans
    rw [rationalTaylorCutDegreeBound,apQ.cX0]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hg.2.1 1)) _
  have hw : (dR G).weightedTotalDegree (amZ.kO 0 1 3) ≤ 6 := by
    have hk : amZ.kO 0 1 3 = i4.indexWeight := by
      funext i
      cases i <;> simp [amZ.kO,i4.indexWeight]
    rw [apQ.b7J,hk]
    exact hg.2.2.1
  have hi : (bmP G τ l.val).weightedTotalDegree Fin.val ≤ d₁₇ := by
    have hU : amZ.U6 0 1 (2+1) = Fin.val := by
      funext i
      simp [amZ.U6]
    have hw' := amZ.dN8 0 1 6 L τ center (dR G) suff (by decide) hw l
    rw [hU] at hw'
    apply hw'.trans
    have hl : l.val < 117000 := l.isLt
    unfold τ d₁₇
    omega
  exact aFz.aIz.mpr ⟨ht,hi,apQ.cJR hi⟩

def short (S : Finset Node) (hs : S.card = spare) (w : Node → K)
    (G : Equation) (P : BL 2) : Chart 2 :=
  ⟨P,T4 G ^ τ,fun i =>
   C (decode S hs (0,fun j => embed (w j.val)) i) * (T4 G ^ τ)
    + ∑ j : Fin L, C (decode S hs (unitV j) i) * bmP G τ j.val⟩

theorem short_mem (S : Finset Node) (hs : S.card = spare) (w : Node → K)
    {G : Equation} (hg : ato target G) (P : BL 2) :
    (short S hs w G P).denominator ∈ shortBand ∧
    ∀ i, (short S hs w G P).numerator i ∈ shortBand := by
  simp only [short]
  refine ⟨denominator_mem hg,fun i => ?_⟩
  have aux {M : ℕ} (P : BL 2) (R : Fin M → BL 2) (c : nU) (b : Fin M → nU)
      (hp : P ∈ shortBand) (hr : ∀ j, R j ∈ shortBand) :
      C c * P + ∑ j, C (b j) * R j ∈ shortBand := by
    simp only [← smul_eq_C_mul]
    exact shortBand.add_mem (shortBand.smul_mem c hp)
      (shortBand.sum_mem fun j _ => shortBand.smul_mem (b j) (hr j))
  exact aux (M:=L) _ (fun j => bmP G τ j.val) (decode S hs (0,fun j => embed (w j.val)) i)
    (fun j => decode S hs (unitV j) i) (denominator_mem hg) (numerator_mem hg)

theorem short_output (S : Finset Node) (hs : S.card = spare) (w : Node → K)
    (G : Equation) (P : BL 2) (u : Fin 3 → nU) (hu : eval u (T4 G) ≠ 0) :
    (short S hs w G P).output u =
      decode S hs (rationalTaylorMap center (dR G) L u, fun j => embed (w j.val)) := by
  have hv : eval u (T4 G ^ τ) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hu
  funext i
  rw [decode_eq]
  simp only [short,Chart.output,map_add,map_sum,map_mul,eval_C]
  rw [add_div,mul_div_cancel_right₀ _ hv,Finset.sum_div]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro l _
  have he : eval u (bmP G τ l.val) =
      eval u (T4 G ^ τ) * rationalTaylorMap center (dR G) L u l :=
    by rw [bmP,T4,map_pow,← aeval_eq_eval (f := u)]
       exact aeval_commonTaylorNumerator center (dR G) u (suff l) hu
  rw [he,div_eq_iff hv]
  ring

theorem short_good (S : Finset Node) (hs : S.card = spare) (w : Node → K)
    (G : Equation) (P : BL 2) (hir : Irreducible P) (hdiv : ¬ P ∣ T4 G) :
    aAQ (short S hs w G P) := by
  refine ⟨hir,fun h => hdiv (hir.prime.dvd_of_dvd_pow h),?_⟩
  intro u hu j
  have hn : eval u (T4 G) ≠ 0 := by
    intro hz
    apply hu.2
    change eval u (T4 G ^ τ) = 0
    rw [map_pow,hz,zero_pow (by decide : τ ≠ 0)]
  rw [short_output _ _ _ _ _ _ hn]
  let v : Sample S := (rationalTaylorMap center (dR G) L u, fun i => embed (w i.val))
  let p := (recover S hs).symm v
  change awb (fun i : Fin k => p.val.coeff i.val) j.val = u j
  have h : awb (fun i : Fin k => p.val.coeff i.val) j.val =
      (Polynomial.taylor center p.val).coeff j.val := by
    rw [Polynomial.taylor_coeff]
    exact apQ.fUf (L:=k) p.val (Polynomial.mem_degreeLT.mp p.property) j.val
  refine h.trans ((read_taylor S hs v ⟨j.val,by exact Nat.lt_of_lt_of_le j.isLt (by decide : 3 ≤ L)⟩).trans ?_)
  exact rationalTaylorCoefficient_initial center (dR G) u j

theorem short_point (S : Finset Node) (hs : S.card = spare) (w : Node → K)
    (G : Equation) (P : BL 2) (f : Polynomial K) (hf : f.degree < k)
    (hw : ∀ i ∈ S, f.eval (node i) = w i) (hg : differentialSpecialization G f = 0)
    (hp : eval (ahT f) P = 0) (hsep : eval (ahT f) (T4 G) ≠ 0) :
    Gp f ∈ (short S hs w G P).aN8 := by
  refine ⟨ahT f,⟨hp,?_⟩,?_⟩
  · change eval (ahT f) (T4 G ^ τ) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hsep
  rw [short_output _ _ _ _ _ _ hsep]
  have hsol : differentialSpecialization (dR G) (f.map embed) = 0 := by
    rw [dR,← map_differentialSpecialization,hg,Polynomial.map_zero]
  have hsep' : jetEvaluation (separant (dR G) (Fin.last 2)) center (ahT f) ≠ 0 := by
    simpa only [T4,← aeval_eq_eval,aeval_initialJetSeparant] using hsep
  let : CharP nU p := charP_of_injective_ringHom embed.injective p
  have hbin (i : ℕ) (hl : 2 < i) (hh : i < L) : (i.choose 2 : nU) ≠ 0 :=
    yP.bQq.c1j 2 le_rfl i hl (Nat.lt_succ_of_lt (hh.trans_le (by decide : L ≤ k)))
  rw [ahT,rationalTaylorMap_polynomialJet _ _ _ hsol hsep' _ hbin]
  exact embed_decode S hs w f hf hw
end
end Koala6978.ScalarRecover
