import ProximityPrize.SubmissionLower.Occupy85

/-! A Frobenius coordinate saving from a common top-variable factor.
The derivative of the exact order is nonzero and preserves all Frobenius
ideals. The vanishing of every possible smaller coordinate then forces
a much higher common power, even on the restricted subspace. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}

private theorem coord_weight {p:ℕ} [Fact p.Prime] [CharP F p] {τ:Type*}
    (b:Module.Basis τ F (FrobSpace F p 1)) (j:τ) (z:Fin 4 → Fin (p^1))
    (W:Jets F) (hn:frobCoord p 1 b j z W ≠ 0) (w:Fin 4 → ℕ) :
    p * (frobCoord p 1 b j z W).weightedTotalDegree w ≤ W.weightedTotalDegree w:=by
  classical
  have hs: (frobCoord p 1 b j z W).support.Nonempty:=by
    by_contra h
    exact hn (support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ hs (fun e => Finsupp.weight w e)
  have hm' :p^1 • m + remToFinsupp z ∈ W.support:=by
    by_contra h
    have hz:=MvPolynomial.notMem_support_iff.mp h
    rw [MvPolynomial.mem_support_iff,coeff_frobCoord,hz,
      show (⟨0⟩:FrobSpace F p 1) = 0 from rfl,map_zero,Finsupp.zero_apply] at hm
    exact hm rfl
  have hle:=MvPolynomial.le_weightedTotalDegree w hm'
  rw [map_add] at hle
  have hfirst:Finsupp.weight w (p^1 • m) ≤ W.weightedTotalDegree w:=
    (Nat.le_add_right _ _).trans hle
  rw [map_nsmul,pow_one,smul_eq_mul] at hfirst
  rw [MvPolynomial.weightedTotalDegree,he]
  exact hfirst

private theorem shape_pow {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

private theorem exact_below {f W:Jets F} {a:ℕ} (h: ¬ f ^ a ∣ W) :
    ∃ b < a,∃ R:Jets F,W = f ^ b * R ∧ ¬ f ∣ R:=by
  induction a with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases ha:f ^ a ∣ W
    · obtain ⟨R,hR⟩:=ha
      refine ⟨a,Nat.lt_succ_self _,R,hR,?_⟩
      rintro ⟨z,hz⟩
      exact h ⟨z,by rw [hR,hz,pow_succ,mul_assoc]⟩
    · obtain ⟨b,hb,hR⟩:=ih ha
      exact ⟨b,Nat.lt_succ_of_lt hb,hR⟩

private theorem onAll_pow {r:ℕ} {W:Jets F} (hw:OnAll D r W) (a:ℕ) :
    OnAll D (r*a) (W ^ a):=by
  intro i hi
  have _:=D.prime i hi
  have h:=hw i hi
  unfold MemSymbolicPower at h ⊢
  rw [map_pow,pow_mul]
  exact Ideal.pow_mem_pow h a

private theorem frobenius_bot_le {R:Type*} [CommRing R] {q:ℕ} (hq:q ≠ 0) :
    frobeniusIdeal (⊥ :Ideal R) q ≤ ⊥ :=by
  unfold frobeniusIdeal
  apply Ideal.span_le.mpr
  rintro y ⟨x,hx,hy⟩
  change y ∈ (⊥ :Ideal R)
  apply Ideal.mem_bot.mpr
  rw [hy,Ideal.mem_bot.mp hx,zero_pow hq]


private theorem derivative_weight86 (j:Fin 4) (U:Jets F) (hn:pderiv j U≠0)
    (w:Fin 4 → ℕ) :
    (pderiv j U).weightedTotalDegree w + w j ≤ U.weightedTotalDegree w:=by
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ (support_nonempty.mpr hn)
    (fun e => Finsupp.weight w e)
  have hs:m + Finsupp.single j 1 ∈ U.support:=by
    rw [mem_support_iff,coeff_pderiv] at hm
    rw [mem_support_iff]
    exact fun hz => hm (by rw [hz,zero_mul])
  have hw:=MvPolynomial.le_weightedTotalDegree w hs
  rw [map_add,Finsupp.weight_single,one_smul] at hw
  rw [weightedTotalDegree,he]
  exact hw

private theorem iterate_weight86 (j:Fin 4) (n:ℕ) (U:Jets F)
    (hn:(pderiv j)^[n] U≠0) (w:Fin 4 → ℕ) :
    ((pderiv j)^[n] U).weightedTotalDegree w + n*w j ≤ U.weightedTotalDegree w:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn ⊢
    have hu:(pderiv j)^[n] U≠0:=fun hz => hn (by rw [hz,map_zero])
    have hd:=derivative_weight86 j _ hn w
    rw [Nat.succ_mul]
    have := ih hu
    omega

private theorem derivative_frob86 (j:Fin 4) (U:Jets F) {p:ℕ} [CharP F p]
    (I:Ideal (Jets F)) (h:U ∈ frobeniusIdeal I p) : pderiv j U ∈ frobeniusIdeal I p:=by
  let V:=frobeniusIdeal I p
  refine Submodule.span_induction (p:=fun x _ => pderiv j x ∈ V) ?_ ?_ ?_ ?_ h
  · rintro x ⟨y,_,he⟩
    rw [he,pderiv_pow,CharP.cast_eq_zero (Jets F) p,zero_mul,zero_mul]
    exact V.zero_mem
  · rw [map_zero]
    exact V.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact V.add_mem ha hb
  · intro a b hb hdb
    rw [smul_eq_mul,pderiv_mul]
    exact V.add_mem (V.mul_mem_left _ hb) (V.mul_mem_left _ hdb)

private theorem iterate_frob86 (j:Fin 4) (n:ℕ) (U:Jets F) {p:ℕ} [CharP F p]
    (I:Ideal (Jets F)) (h:U ∈ frobeniusIdeal I p) : (pderiv j)^[n] U ∈ frobeniusIdeal I p:=by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_frob86 j _ I ih

private theorem derived_coord86 {p:ℕ} [Fact p.Prime] [CharP F p]
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {U:Jets F} (n:ℕ) (hn:(pderiv 3)^[n] U ≠ 0) (hu:OnAll D (2*p) U) :
    ∃ G:Jets F,G ≠ 0 ∧
      (∀ w:Fin 4 → ℕ,p * G.weightedTotalDegree w + n*w 3 ≤ U.weightedTotalDegree w) ∧
      ∀ i ∈ D.T,G ∈ D.P i:=by
  classical
  let b:=Module.Basis.ofVectorSpace F (FrobSpace F p 1)
  have hpow:OnAll D (2 * p^1) U:=by simpa only [pow_one] using hu
  have hmem (i:ι) (hi:i ∈ D.T):U ∈ frobeniusIdeal (D.P i) (p ^ 1):=by
    have _:=D.prime i hi
    have ht: (D.P i).height ≤ (↑(2:ℕ):ℕ∞):=by simpa using (hht i hi).le
    exact mem_frobeniusIdeal_of_mem_maximalIdeal_pow p 1
      (P:=D.P i) (h:=2) (f:=U) (by decide) ht (hpow i hi)
  have hbot:frobeniusIdeal (⊥ :Ideal (Jets F)) (p ^ 1) ≤ ⊥ :=
    frobenius_bot_le (pow_ne_zero 1 (Fact.out:p.Prime).ne_zero)
  have hD (i:ι) (hi:i ∈ D.T):(pderiv 3)^[n] U ∈ frobeniusIdeal (D.P i) (p ^ 1):=by
    rw [pow_one]
    exact iterate_frob86 3 n U (D.P i) (by simpa only [pow_one] using hmem i hi)
  by_contra hnone
  apply hn
  apply Ideal.mem_bot.mp
  refine hbot ?_
  apply mem_frobeniusIdeal_of_forall_frobCoord_mem p 1 b
  intro j z
  rw [Ideal.mem_bot]
  by_contra hG
  exact hnone ⟨frobCoord p 1 b j z ((pderiv 3)^[n] U),hG,
    fun w => (Nat.add_le_add_right (coord_weight b j z _ hG w) _).trans
      (iterate_weight86 3 n U hn w),
    fun i hi => frobCoord_mem_of_mem_frobeniusIdeal p 1 b j z (D.P i) (hD i hi)⟩


/-- For a cut shrunken by one triple-weight per copy of the common
factor, either the layer yields the lower chart or the row contains
all the way to the first exponent that reaches a whole p-th power. -/
theorem derivative_obstruction86 [CharP F K1.p]
    (hht:∀ i ∈ D.T,(D.P i).height=2) {k a d e:ℕ}
    (ha:2*K1.p ≤ k*a) (he:∀ n<e,n*a < K1.p) {f:Jets F}
    (hf:Irreducible f) (ht:0 < f.degreeOf 3) (hp:f.degreeOf 3 < K1.p)
    (hd:∀ W∈layer D J k, f^d ∣ W) {cut r:Shape}
    (hc:InBox (blockBox ⟨cut.b-d,cut.j-3*d,cut.t-d⟩ a) r)
    (hno: ¬ Chart85 D r) :
    ∀ W∈layer D J k, InBox (shape4 W) cut → f^e ∣ W:=by
  have _:Fact (Nat.Prime K1.p):= ⟨k1_p_prime⟩
  intro W hW hw
  by_contra h
  obtain ⟨n,hle,R,hR,hfR⟩:=exact_below h
  have hnd:d ≤ n:=by
    by_contra! hdn
    have hdv:=hd W hW
    rw [hR] at hdv
    have hh:f^n * f ∣ f^n * R:=by
      rw [← pow_succ]
      exact (pow_dvd_pow f hdn).trans hdv
    exact hfR ((mul_dvd_mul_iff_left (pow_ne_zero n hf.ne_zero)).mp hh)
  have hn:W≠0:=fun hz => h (by rw [hz]; exact dvd_zero _)
  have hder:(pderiv 3)^[n*a] (W^a) ≠ 0:=by
    rw [hR,mul_pow,← pow_mul]
    have hn' :=exact_partial hf 3 (proper_partial hf.ne_zero _ ht hp) (he n hle)
      (g:=R^a) (fun z => hfR (hf.prime.dvd_of_dvd_pow z))
    exact fun hz => hn' (by rw [hz]; exact dvd_zero _)
  have hpower:=onAll_mono D (onAll_pow D ((mem_layer D).mp hW).2 a) ha
  obtain ⟨G,hG,hg,hmem⟩:=derived_coord86 D (p:=K1.p) hht (n*a) hder hpower
  have hpw:=shape_pow hn a
  have hs {z x c t w l:ℕ} (h:K1.p*z+n*a*w ≤ x) (hx:x = a*t) (ht':t ≤ c)
      (hl:a*(c-w*d)/K1.p ≤ l):z ≤ l:=by
    refine le_trans ((Nat.le_div_iff_mul_le k1_p_prime.pos).mpr ?_) hl
    have hh:=h.trans (hx.le.trans (Nat.mul_le_mul_left a ht'))
    have hw:w*d ≤ w*n:=Nat.mul_le_mul_left _ hnd
    have hh' : a*(w*d) ≤ n*a*w:=by rw [mul_comm n,mul_assoc,mul_comm w]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hnd)
    rw [Nat.mul_sub_left_distrib,mul_comm z]
    omega
  apply hno
  refine ⟨G,hG,⟨hs (w:=1) ?_ hpw.1 hw.1 ?_,hs (w:=3) ?_ hpw.2.1 hw.2.1 hc.2.1,
    hs (w:=1) ?_ hpw.2.2 hw.2.2 ?_⟩,hmem⟩
  · rw [shape4_b_eq,shape4_b_eq]
    exact hg _
  · rw [one_mul]
    exact hc.1
  · exact hg Fin.val
  · rw [shape4_t_eq,shape4_t_eq]
    simpa only [Pi.single_eq_same] using hg (Pi.single (3:Fin 4) 1)
  · rw [one_mul]
    exact hc.2.2

end
end Koala6979.Part41
