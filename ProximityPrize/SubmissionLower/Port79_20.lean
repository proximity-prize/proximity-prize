import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

/-! One-block input for Koala Lower 70.39 at overheads 1 through 975. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace Koala6979.Part20
noncomputable section

open Polynomial
open P1 (I K node)
open K1_13 (Geom embed extend PoleData)
open scoped Polynomial

variable {cap:ℕ} {u:P1.Words} {del:Finset I}
variable {w:I → K} {Γ:Finset K} {s:K → Polynomial K}

/-- The word and the polynomial map stay fixed on passing to any subfamily. -/
structure Messages (w:I → K) (Γ:Finset K) (s:K → Polynomial K):Prop where
  distinct:Set.InjOn s (Γ:Set K)
  degree: ∀ γ ∈ Γ,(s γ).natDegree ≤ 132360
  hits: ∀ γ ∈ Γ,∃ B:Finset I,179050 ≤ B.card ∧
    ∀ i ∈ B,(s γ).eval (node i) = w i

theorem Messages.mono (m:Messages w Γ s) {Δ:Finset K} (sub:Δ ⊆ Γ) :
    Messages w Δ s:=
  ⟨m.distinct.mono sub,fun γ hγ => m.degree γ (sub hγ),fun γ hγ => m.hits γ (sub hγ)⟩

/-- Keep the precise divisor and seed map visible to consumers of the pole. -/
structure Aligned (M:P1.ModelAt cap u del) (P:PoleData Γ s):Prop where
  height:P.H.natDegree = M.overhead.toNat
  divides:P.H ∣ extend M.E
  label:P.z = fun γ => embed (M.label γ)
  factor:P.c = extend M.factor
  offset:P.q = extend M.Q
  first:P.a₀ = extend M.A₀
  second:P.a₁ = extend M.A₁

/-- The nonnegative overhead spends the degree left after removing the
factor and amplitude. The amplitude is also charged in the model height. -/
theorem height_budget (M:P1.ModelAt cap u del) (lo:1 ≤ M.overhead) :
    M.overhead.toNat + M.factor.natDegree + P0.amplitudeDegree M.A₀ M.A₁ = M.E.natDegree ∧
    M.overhead.toNat + M.factor.natDegree + 2 * P0.amplitudeDegree M.A₀ M.A₁ ≤ cap:=by
  have hb:=M.height_bound
  unfold P1.ModelAt.overhead at lo ⊢
  constructor <;> omega

theorem scalar_degree (M:P1.ModelAt cap u del) (F:P1.FamilyAt 179050 M Γ)
    (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- Choose one divisor over the algebraic closure, counting root multiplicities.
Every unit is pulled back along this same divisor. -/
theorem of_family (M:P1.ModelAt cap u del) (F:P1.FamilyAt 179050 M Γ)
    (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 975) :
    Messages M.word Γ F.scalar ∧ ∃ P:PoleData Γ F.scalar,Aligned M P:=by
  have deg:=scalar_degree M F
  refine ⟨⟨F.distinct,?_,?_⟩,?_⟩
  · intro γ hγ
    exact (deg γ hγ).trans (by omega)
  · intro γ hγ
    let b:=F.mark γ hγ
    exact ⟨b.bad.support,b.bad.agreement,b.scalar_hits⟩
  have avail:M.overhead.toNat ≤ (extend M.E).natDegree:=by
    rw [extend,natDegree_map]
    have:= (height_budget M lo).1
    omega
  obtain ⟨H,mon,ht,dv⟩:=K1_13.trim_divisor _ (M.E_monic.map embed) _ avail
  have unit {B:Polynomial K} (h:IsCoprime B M.E):IsCoprime (extend B) H:=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right dv
  let z:=fun γ => embed (M.label γ)
  have amp (γ:K) :
      extend (M.amplitude γ) = extend M.A₀ + C (z γ) * extend M.A₁:=by
    simp only [extend,P1.ModelAt.amplitude,z,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C]
  refine ⟨⟨H,mon,?_,?_,?_,z,?_,extend M.factor,extend M.Q,extend M.A₀,
    extend M.A₁,unit M.coprime_factor.symm,unit M.offset_reduced,
    unit M.first_amplitude_unit,?_,?_⟩,⟨ht,dv,rfl,rfl,rfl,rfl,rfl⟩⟩
  · rw [ht]
    constructor <;> omega
  · intro i hz
    have ne: (extend M.E).eval (embed (node i)) ≠ 0:=by
      rw [Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U,eq⟩:=dv
    apply ne
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [eq,Polynomial.eval_mul,hz,zero_mul]
  · rw [ht]
    exact deg
  · intro a b eq
    exact sub_left_inj.mp (embed.injective eq)
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    let b:=F.mark γ hγ
    have d:M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q:=
      ⟨M.decoder b.bad,by rw [← b.identity,sub_add_cancel]⟩
    rw [← amp]
    simpa only [extend,z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using dv.trans (Polynomial.map_dvd embed d)

/-- A translation moves both the target value and every message.
This equivalence also records all misses outside the chosen supports. -/
theorem sub_hit_iff (f T:Polynomial K) (i:I) (v:K) :
    (f - T).eval (node i) = v - T.eval (node i) ↔ f.eval (node i) = v:=by
  rw [Polynomial.eval_sub,sub_left_inj]

theorem Messages.shift (m:Messages w Γ s) (T:Polynomial K)
    (bound:T.natDegree ≤ 132360) :
    Messages (fun i => w i - T.eval (node i)) Γ (fun γ => s γ - T):=by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb e
    exact m.distinct ha hb (sub_left_inj.mp e)
  · intro γ hγ
    exact (natDegree_sub_le ..).trans (max_le (m.degree γ hγ) bound)
  · intro γ hγ
    obtain ⟨B,size,hits⟩:=m.hits γ hγ
    exact ⟨B,size,fun i hi => (sub_hit_iff _ _ _ _).mpr (hits i hi)⟩

/-- The coefficient of the message in a pole congruence. -/
def multiplier (P:PoleData Γ s) (γ:K):Polynomial Geom:=
  P.c * (P.a₀ + C (P.z γ) * P.a₁)

/-- At any marked seed, preserving the residue is equivalent to this divisibility.
Agreement alone does not impose it. -/
theorem shift_residue_iff (P:PoleData Γ s) {γ:K} (hγ:γ ∈ Γ) (T:Polynomial K) :
    P.H ∣ multiplier P γ * extend (s γ - T) + C (P.z γ) * P.q ↔ P.H ∣ extend T:=by
  have eq:extend (s γ - T) = extend (s γ) - extend T:=by
    simp only [extend,Polynomial.map_sub]
  have orig:P.H ∣ multiplier P γ * extend (s γ) + C (P.z γ) * P.q:=
    P.residue γ hγ
  rw [eq,mul_sub,sub_add_eq_add_sub]
  constructor
  · intro h
    have d:P.H ∣ multiplier P γ * extend T:=by
      simpa only [sub_sub_cancel] using dvd_sub orig h
    exact (P.c_unit.mul_left (P.regular γ hγ)).symm.dvd_of_dvd_mul_left d
  · exact fun h => dvd_sub orig (h.mul_left _)

/-- Retain the same chart data when translating by a multiple of the trimmed pole. -/
def shiftPole (P:PoleData Γ s) (T:Polynomial K) (dv:P.H ∣ extend T)
    (bound:T.natDegree ≤ 131071 + P.H.natDegree) :
    PoleData Γ (fun γ => s γ - T) where
  H:=P.H
  monic:=P.monic
  small:=P.small
  nodes:=P.nodes
  degree:=fun γ hγ => (natDegree_sub_le ..).trans (max_le (P.degree γ hγ) bound)
  z:=P.z
  injective:=P.injective
  c:=P.c
  q:=P.q
  a₀:=P.a₀
  a₁:=P.a₁
  c_unit:=P.c_unit
  q_unit:=P.q_unit
  a₀_unit:=P.a₀_unit
  regular:=P.regular
  residue:=fun _ hγ => (shift_residue_iff P hγ T).mpr dv

theorem shifted_of_family (M:P1.ModelAt cap u del) (F:P1.FamilyAt 179050 M Γ)
    (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 975)
    (T:Polynomial K) (multiple:M.E ∣ T) (bound:T.natDegree ≤ 131071 + M.overhead.toNat) :
    Messages (fun i => M.word i - T.eval (node i)) Γ (fun γ => F.scalar γ - T) ∧
      ∃ P:PoleData Γ (fun γ => F.scalar γ - T),Aligned M P:=by
  obtain ⟨m,P,h⟩:=of_family M F lo hi
  have dv:=h.divides.trans (Polynomial.map_dvd embed multiple)
  have b:T.natDegree ≤ 131071 + P.H.natDegree:=by rw [h.height]; exact bound
  exact ⟨m.shift T (by omega),shiftPole P T dv b,
    ⟨h.height,h.divides,h.label,h.factor,h.offset,h.first,h.second⟩⟩

/-- Restrict labels without choosing another divisor or changing any seed. -/
def restrictPole (P:PoleData Γ s) {Δ:Finset K} (sub:Δ ⊆ Γ):PoleData Δ s:=
  ⟨P.H,P.monic,P.small,P.nodes,fun γ hγ => P.degree γ (sub hγ),P.z,
    P.injective,P.c,P.q,P.a₀,P.a₁,P.c_unit,P.q_unit,P.a₀_unit,
    fun γ hγ => P.regular γ (sub hγ),fun γ hγ => P.residue γ (sub hγ)⟩

/-- Cross multiplication cancels the mixed seed term, even for a nonreduced pole. -/
theorem residue_difference (P:PoleData Γ s) {γ δ:K} (hγ:γ ∈ Γ) (hδ:δ ∈ Γ) :
    P.H ∣ multiplier P γ * multiplier P δ * (extend (s γ) - extend (s δ)) -
      C (P.z δ - P.z γ) * (P.q * P.c * P.a₀):=by
  calc
    P.H ∣ multiplier P δ * (multiplier P γ * extend (s γ) + C (P.z γ) * P.q) -
        multiplier P γ * (multiplier P δ * extend (s δ) + C (P.z δ) * P.q):=
      dvd_sub ((P.residue γ hγ).mul_left _) ((P.residue δ hδ).mul_left _)
    _ = _:=by
      unfold multiplier
      rw [map_sub]
      ring

theorem residue_separation (P:PoleData Γ s) {γ δ:K}
    (hγ:γ ∈ Γ) (hδ:δ ∈ Γ) (ne:γ ≠ δ) :
    IsCoprime (extend (s γ) - extend (s δ)) P.H:=by
  have nz:P.z δ - P.z γ ≠ 0:=sub_ne_zero.mpr (fun e => ne (P.injective e.symm))
  have hu:IsUnit (C (P.z δ - P.z γ)):=isUnit_C.mpr nz.isUnit
  have cop:IsCoprime (C (P.z δ - P.z γ) * (P.q * P.c * P.a₀)) P.H:=
    (isCoprime_mul_unit_left_left hu _ _).mpr
      ((P.q_unit.mul_left P.c_unit).mul_left P.a₀_unit)
  obtain ⟨x,y,bez⟩:=cop
  obtain ⟨U,eq⟩:=residue_difference P hγ hδ
  exact ⟨x * (multiplier P γ * multiplier P δ),y - x * U,
    by linear_combination bez + x * eq⟩

/-- Moving the origin to any marked message is possible even if that
message is a unit at the pole. Both seed and coefficients move with it. -/
def recenterPole (P:PoleData Γ s) {a:K} (ha:a ∈ Γ) :
    PoleData Γ (fun γ => s γ - s a):=by
  have unit:IsCoprime (multiplier P a) P.H:=P.c_unit.mul_left (P.regular a ha)
  have amp (γ:K):P.a₀ + C (P.z a) * P.a₁ + C (P.z γ - P.z a) * P.a₁ =
      P.a₀ + C (P.z γ) * P.a₁:=by
    rw [map_sub]
    ring
  refine ⟨P.H,P.monic,P.small,P.nodes,
    fun γ hγ => (natDegree_sub_le ..).trans (max_le (P.degree γ hγ) (P.degree a ha)),
    fun γ => P.z γ - P.z a,?_,P.c * multiplier P a,P.q * P.c * P.a₀,
    P.a₀ + C (P.z a) * P.a₁,P.a₁,P.c_unit.mul_left unit,
    (P.q_unit.mul_left P.c_unit).mul_left P.a₀_unit,P.regular a ha,?_,?_⟩
  · intro b c e
    exact P.injective (sub_left_inj.mp e)
  · intro γ hγ
    rw [amp]
    exact P.regular γ hγ
  · intro γ hγ
    rw [amp]
    calc
      P.H ∣ multiplier P γ * multiplier P a * (extend (s γ) - extend (s a)) -
          C (P.z a - P.z γ) * (P.q * P.c * P.a₀):=residue_difference P hγ ha
      _ = _:=by
        simp only [multiplier,extend,Polynomial.map_sub,map_sub]
        ring

theorem at_label (M:P1.ModelAt cap u del) (F:P1.FamilyAt 179050 M Γ)
    (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 975) {a:K} (ha:a ∈ Γ) :
    Messages (fun i => M.word i - (F.scalar a).eval (node i)) Γ
      (fun γ => F.scalar γ - F.scalar a) ∧
    ∃ P:PoleData Γ (fun γ => F.scalar γ - F.scalar a),
      P.H.natDegree = M.overhead.toNat ∧ P.H ∣ extend M.E ∧
      P.z = fun γ => embed (γ - a):=by
  obtain ⟨m,P,hp⟩:=of_family M F lo hi
  refine ⟨m.shift (F.scalar a) (m.degree a ha),recenterPole P ha,hp.height,hp.divides,?_⟩
  funext γ
  change P.z γ - P.z a = embed (γ - a)
  rw [hp.label]
  simp only [P1.ModelAt.label,map_sub]
  ring

/-- Applies also to a quotient supplied by a rational residue chart.
Any perturbation vanishing on the support preserves all of these contacts. -/
theorem Messages.restored_hits (m:Messages w Γ s) {γ:K} (hγ:γ ∈ Γ)
    {H T R:Polynomial Geom} (eq:extend (s γ) = H * T + R) :
    ∃ B:Finset I,179050 ≤ B.card ∧ ∀ i ∈ B,∀ U:Polynomial Geom,
      U.eval (embed (node i)) = 0 →
      (H * (T + U) + R).eval (embed (node i)) = embed (w i):=by
  obtain ⟨B,size,hits⟩:=m.hits γ hγ
  refine ⟨B,size,?_⟩
  intro i hi U hz
  rw [mul_add,add_right_comm,← eq,Polynomial.eval_add,Polynomial.eval_mul,hz,
    mul_zero,add_zero,extend,Polynomial.eval_map_apply,hits i hi]

/-- Direct monic division supplies a degree-bounded quotient for each seed. -/
theorem quotient_of_pole (P:PoleData Γ s) {γ:K} (hγ:γ ∈ Γ) :
    ∃ T R:Polynomial Geom,T.natDegree ≤ 131071 ∧ R.natDegree < P.H.natDegree ∧
      extend (s γ) = P.H * T + R ∧
      P.H ∣ multiplier P γ * R + C (P.z γ) * P.q:=by
  let S:=extend (s γ)
  have hn:P.H ≠ 1:=by
    intro e
    have pos:=P.small.1
    rw [e,natDegree_one] at pos
    omega
  refine ⟨S /ₘ P.H,S %ₘ P.H,?_,natDegree_modByMonic_lt _ P.monic hn,?_,?_⟩
  · rw [natDegree_divByMonic _ P.monic]
    have hd:S.natDegree ≤ 131071 + P.H.natDegree:=
      natDegree_map_le.trans (P.degree γ hγ)
    omega
  · rw [add_comm]
    exact (modByMonic_add_div S P.H).symm
  · rw [modByMonic_eq_sub_mul_div,mul_sub,sub_add_eq_add_sub]
    exact dvd_sub (P.residue γ hγ) ((dvd_mul_right P.H _).mul_left _)

section Incidence
open Finset
open K1_13_6 (CurveSections Pieces)
open ProximityPrize.Benchmark
open scoped BigOperators Classical

/-- Count hits of the other labels on the misses of one fixed label. Each
other label contributes at least A - D, and every such site is proper. -/
theorem section_capacity (m:Messages w Γ s) (d:ℕ)
    (bound: ∀ i:I,(∃ γ ∈ Γ,(s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46680 * Γ.card ≤ 83084 * d + 46680:=by
  classical
  rcases Γ.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · simp [e]
  let hits (b:K):=univ.filter fun i:I => (s b).eval (node i) = w i
  let miss:=univ \ hits a
  have many (b:K) (hb:b ∈ Γ):179050 ≤ (hits b).card:=by
    obtain ⟨B,size,hit⟩:=m.hits b hb
    exact size.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hit i hi⟩)
  have few:miss.card ≤ 83094:=by
    dsimp only [miss]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    have:=many a ha
    omega
  have row (b:K) (hb:b ∈ Γ.erase a) :
      46690 ≤ (miss.filter fun i => (s b).eval (node i) = w i).card:=by
    obtain ⟨ne,hb'⟩:=mem_erase.mp hb
    have hn:s b - s a ≠ 0:=sub_ne_zero.mpr (fun eq => ne (m.distinct hb' ha eq))
    have meet: (hits b ∩ hits a).card ≤ 132360:=by
      refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
        (s b - s a) hn _ ?_).trans ((natDegree_sub_le ..).trans
          (max_le (m.degree b hb') (m.degree a ha)))
      intro i hi
      obtain ⟨ib,ia⟩:=mem_inter.mp hi
      rw [eval_sub,(mem_filter.mp ib).2,(mem_filter.mp ia).2,sub_self]
    have diff:46690 ≤ (hits b \ hits a).card:=by
      have eq:=card_sdiff_add_card_inter (hits b) (hits a)
      have:=many b hb'
      omega
    refine diff.trans (card_le_card ?_)
    intro i hi
    obtain ⟨ib,ia⟩:=mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ia⟩,(mem_filter.mp ib).2⟩
  have col (i:I) (hi:i ∈ miss) :
      ((Γ.erase a).filter fun b => (s b).eval (node i) = w i).card ≤ d:=by
    have bad: (s a).eval (node i) ≠ w i:=
      fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (card_le_card (filter_subset_filter (fun b => (s b).eval (node i) = w i)
      (erase_subset a Γ))).trans
      (bound i ⟨a,ha,bad⟩)
  have count: (Γ.card - 1) * 46690 ≤ 83094 * d:=by
    calc
      _ = ∑ _b ∈ Γ.erase a,46690:=by simp [card_erase_of_mem ha]
      _ ≤ ∑ b ∈ Γ.erase a,(miss.filter fun i => (s b).eval (node i) = w i).card:=
        sum_le_sum row
      _ = ∑ i ∈ miss,((Γ.erase a).filter fun b => (s b).eval (node i) = w i).card:=by
        simp only [card_eq_sum_ones,sum_filter]
        exact sum_comm
      _ ≤ ∑ _i ∈ miss,d:=sum_le_sum col
      _ = miss.card * d:=by simp
      _ ≤ _:=Nat.mul_le_mul_right _ few
  have restored : (Γ.card - 1) * 46680 ≤ 83084 * d := by
    have scaled := Nat.mul_le_mul_right 46680 count
    have ratio : (83094 * 46680 : ℕ) ≤ 83084 * 46690 := by decide
    have step : ((Γ.card - 1) * 46680) * 46690 ≤ (83084 * d) * 46690 := by
      calc
        _ = ((Γ.card - 1) * 46690) * 46680 := by ac_rfl
        _ ≤ (83094 * d) * 46680 := scaled
        _ = (83094 * 46680) * d := by ac_rfl
        _ ≤ (83084 * 46690) * d := Nat.mul_le_mul_right d ratio
        _ = (83084 * d) * 46690 := by ac_rfl
    exact Nat.le_of_mul_le_mul_right step (by decide)
  omega

theorem curve_capacity_integral {d:ℕ} (m:Messages w Γ s)
    (hc:CurveSections Γ s d) (hd:0 < d):Γ.card ≤ 2 * d:=by
  have:=section_capacity m d (fun i => hc (node i) (w i))
  omega

/-- The two curve payments for the low window only require positivity on
each piece. Overlaps between pieces are allowed. -/
theorem pieces_curve_capacity_integral (C:Pieces Γ) (m:Messages w Γ s)
    (hc:C.curves s) (hd: ∀ i,0 < C.degree i):C.union.card ≤ 2 * C.total:=by
  classical
  calc
    _ ≤ ∑ i,(C.piece i).card:=card_biUnion_le
    _ ≤ ∑ i:Fin C.n,2 * C.degree i:=
      sum_le_sum fun i _ => curve_capacity_integral (m.mono (C.subset i)) (hc i) (hd i)
    _ = _:=by rw [Pieces.total,mul_sum]

end Incidence

end
end Koala6979.Part20
