import ProximityPrize.SubmissionLower.R6966ProofPadeRawField
import ProximityPrize.SubmissionLower.R6966ProofPadeChart
set_option Elab.async false

-- merged module R6966ProofPadeIntegralGraph
section Merged_R6966ProofPadeIntegralGraph

set_option Elab.async false

namespace Research6966.PadeIntegralGraph
open Polynomial Finset Module
open K1_14 (L FX Seeds)
open K1_14_1 (jetConstant)
open K1_14_1_4 (doubleMap evalRaw)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option maxSynthPendingDepth 16

private abbrev k:=K1_14_1.SeedField
private abbrev B:=K1_14_3.SeedField

def joint : FractionRing k[X] →+* B := IsFractionRing.lift PadeRawField.eval_injective

theorem joint_raw (x:k[X]) : joint (algebraMap k[X] (FractionRing k[X]) x)=evalRaw x :=
  IsFractionRing.lift_algebraMap PadeRawField.eval_injective x

private theorem restrict_joint : joint.comp (algebraMap k[X] (FractionRing k[X]))=evalRaw :=
  RingHom.ext joint_raw

/-- Both orders of adjoining the physical coordinate and the seeds give
the same rational function field, including in positive characteristic. -/
theorem joint_surjective : Function.Surjective joint := by
  let S:=joint.fieldRange
  have raw (p:k[X]) : evalRaw p∈S :=
    ⟨algebraMap k[X] (FractionRing k[X]) p,IsFractionRing.lift_algebraMap PadeRawField.eval_injective p⟩
  have physical (p:L[X]) : algebraMap FX B (algebraMap L[X] FX p)∈S :=
    RingHom.congr_fun K1_14_1_4.evalRaw_physical p ▸ raw (p.map (algebraMap L k))
  have scalar (p:FX) : algebraMap FX B p∈S := by
    obtain ⟨n,d,_,rfl⟩:=IsFractionRing.div_surjective L[X] p
    rw [map_div₀]
    exact S.div_mem (physical n) (physical d)
  have seed (p:Seeds) : algebraMap Seeds B p∈S := by
    induction p using MvPolynomial.induction_on with
    | C x =>
      change algebraMap Seeds B (algebraMap FX Seeds x)∈S
      rw [←IsScalarTower.algebraMap_apply]
      exact scalar x
    | add p q hp hq=>rw [map_add];exact S.add_mem hp hq
    | mul_X p i hp=>
      rw [map_mul]
      exact S.mul_mem hp (K1_14_1_4.evalRaw_seed i ▸ raw _)
  intro z
  obtain ⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective Seeds z
  exact S.div_mem (seed p) (seed q)

private def jointEquiv : FractionRing k[X] ≃+* B :=
  RingEquiv.ofBijective joint ⟨joint.injective,joint_surjective⟩

private theorem double_comp {R A F:Type*} [CommSemiring R] [CommSemiring A] [CommSemiring F]
    (g:A→+*F) (f:R→+*A) (P:R[X][X]) :
    doubleMap g (doubleMap f P)=doubleMap (g.comp f) P := by
  ext j i;simp only [doubleMap,coe_mapRingHom,coeff_map,RingHom.comp_apply]

private theorem double_jet {R A:Type*} [CommSemiring R] [CommSemiring A] (f:R→+*A) (c:R) :
    doubleMap f (jetConstant c)=jetConstant (f c) := by
  simp only [doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,Polynomial.map_C]

theorem clear_two {R:Type*} [CommRing R] [IsDomain R] (P:(FractionRing R)[X][X]) :
    ∃ (D:R[X][X]) (d:R),d≠0 ∧ doubleMap (algebraMap R (FractionRing R)) D =
      jetConstant (algebraMap R (FractionRing R) d)*P := by
  classical
  let f:=algebraMap R (FractionRing R)
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A,a,anz,first⟩:=hp
    obtain ⟨B,b,bnz,second⟩:=hq
    exact ⟨jetConstant b*A+jetConstant a*B,a*b,mul_ne_zero anz bnz,by
      rw [map_add,map_mul,map_mul,double_jet,double_jet,first,second,map_mul,map_mul]
      ring⟩
  | monomial n q =>
    let N:=IsLocalization.integerNormalization (nonZeroDivisors R) q
    obtain ⟨d,hd,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
    have cq:N.map f=C (f d)*q := by simpa only [Algebra.smul_def,Polynomial.algebraMap_apply] using eq
    refine ⟨monomial n N,d,nonZeroDivisors.ne_zero hd,?_⟩
    change (monomial n N).map (mapRingHom f)=C (C (f d))*monomial n q
    rw [map_monomial,coe_mapRingHom,cq,C_mul_monomial]

private theorem primitive_part {R F:Type*} [CommRing R] [IsDomain R] [Field F]
    [UniqueFactorizationMonoid R[X]] (f:R→+*F) (inj:Function.Injective f)
    (P:F[X][X]) (prim:P.IsPrimitive) (D:R[X][X]) (d:R) (nd:d≠0)
    (mapped:doubleMap f D=jetConstant (f d)*P) :
    ∃ (G:R[X][X]) (c:F),G.IsPrimitive ∧ c≠0 ∧ doubleMap f G=jetConstant c*P := by
  classical
  have dn:f d≠0 := (map_ne_zero_iff _ inj).mpr nd
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=R[X])
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid R[X]
  have content : C (D.content.map f)*doubleMap f D.primPart=jetConstant (f d)*P := by
    calc
      _ = doubleMap f (C D.content*D.primPart) := by
        simp only [map_mul,doubleMap,coe_mapRingHom,Polynomial.map_C]
      _ = _ := D.eq_C_content_mul_primPart ▸ mapped
  have unitScalar:IsUnit (jetConstant (f d):F[X][X]) :=
    isUnit_C.mpr (isUnit_C.mpr dn.isUnit)
  have cd:C (D.content.map f)∣P :=
    (associated_unit_mul_left _ _ unitScalar).dvd_iff_dvd_right.mp ⟨_,content.symm⟩
  obtain ⟨a,ua,coeff⟩:=Polynomial.isUnit_iff.mp (prim _ cd)
  rw [←coeff] at content
  refine ⟨D.primPart,f d/a,D.isPrimitive_primPart,div_ne_zero dn ua.ne_zero,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (C_ne_zero.mpr ua.ne_zero) : (jetConstant a:F[X][X])≠0)
  change C (C a)*doubleMap f D.primPart = jetConstant a*(jetConstant (f d/a)*P)
  rw [content,←mul_assoc,←map_mul]
  congr 2
  field_simp [ua.ne_zero]

/-- Clear every coefficient into the raw polynomial ring with one scalar
and then divide out all common content in the ordinate and physical variables. -/
theorem raw_model (P:B[X][X]) (prim:P.IsPrimitive) :
    ∃ (G:K1_14_1.RawSource) (c:B),G.IsPrimitive ∧ c≠0 ∧ doubleMap evalRaw G=jetConstant c*P := by
  classical
  let H:=doubleMap jointEquiv.symm.toRingHom P
  obtain ⟨D,d,nd,eq⟩:=clear_two (R:=k[X]) H
  have back:doubleMap joint H=P := by
    ext j i
    simp only [H,doubleMap,coe_mapRingHom,coeff_map]
    exact jointEquiv.apply_symm_apply _
  have mapped:doubleMap evalRaw D=jetConstant (evalRaw d)*P := by
    have test:=congrArg (doubleMap joint) eq
    rw [double_comp,map_mul,double_jet,back] at test
    rwa [restrict_joint,joint_raw] at test
  exact primitive_part evalRaw PadeRawField.eval_injective P prim D d nd mapped

/-- A primitive representative with polynomial seed coefficients in the
native bank. Its two seed degrees are shared by all rows and cutoffs. -/
theorem native_model (P:B[X][X]) (prim:P.IsPrimitive) :
    ∃ (G:K1_14.Jet) (c:B),G.IsPrimitive ∧ c≠0 ∧
      doubleMap (algebraMap Seeds B) G=jetConstant c*P := by
  obtain ⟨D,d,nd,eq⟩:=clear_two (R:=Seeds) P
  exact primitive_part (algebraMap Seeds B) (IsFractionRing.injective Seeds B) P prim D d nd eq


end
end Research6966.PadeIntegralGraph

end Merged_R6966ProofPadeIntegralGraph

-- merged module R6966ProofHelperPhysicalModel
section Merged_R6966ProofHelperPhysicalModel

set_option Elab.async false

namespace Research6966.HelperPhysicalModel
open Polynomial
open K1_14 (Jet Seeds)
open K1_14_1 (PoleData CRTLift RawSource jetConstant centerEval)
open K1_14_1_4 (doubleMap specialized evalRaw)
open K1_14_3 (SeedField)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 750000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

private theorem other_unit {R:Type*} [CommRing R] [IsDomain R] {H P Q:R}
    (hn:H≠0) (eq:H=P*Q) (dv:H∣P) : IsUnit Q := by
  obtain ⟨t,id⟩:=dv
  have pn:=left_ne_zero_of_mul (eq ▸ hn)
  have cancel:P*1=P*(Q*t):=by rw [mul_one,←mul_assoc,←eq];exact id
  exact IsUnit.of_mul_eq_one t (mul_left_cancel₀ pn cancel).symm

/-- Localizing the seed coefficients of a positive-slope prime preserves
irreducibility. A factorization after localization would clear to two native
polynomial factors, one of which must contain the original prime. -/
theorem generic_prime {R:Type*} [CommRing R] [IsDomain R] {N:R[X][X]}
    (pr:Prime N) (slope:0<N.natDegree) :
    Irreducible (doubleMap (algebraMap R (FractionRing R)) N) := by
  classical
  let f:=algebraMap R (FractionRing R)
  let φ:=doubleMap f
  have fi:=IsFractionRing.injective R (FractionRing R)
  have inject:Function.Injective φ:=map_injective _ (map_injective _ fi)
  have hn:φ N≠0:=(map_ne_zero_iff φ inject).mpr pr.ne_zero
  have positive:0<(φ N).natDegree := by
    change 0<(N.map (mapRingHom f)).natDegree
    rwa [natDegree_map_eq_of_injective (map_injective f fi)]
  refine ⟨fun unit=>positive.ne' (natDegree_eq_zero_of_isUnit unit),?_⟩
  intro P Q eq
  change φ N=P*Q at eq
  obtain ⟨A,a,an,hA⟩:=PadeIntegralGraph.clear_two (R:=R) P
  obtain ⟨B,b,bn,hB⟩:=PadeIntegralGraph.clear_two (R:=R) Q
  have prod:A*B=jetConstant (a*b)*N := by
    apply inject
    have c (x:R):φ (jetConstant x)=jetConstant (f x) := by
      simp only [φ,doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,Polynomial.map_C]
    calc
      φ (A*B) = φ A*φ B := map_mul _ _ _
      _ = (jetConstant (f a)*P)*(jetConstant (f b)*Q) := by rw [←hA,←hB]
      _ = jetConstant (f (a*b))*φ N := by rw [map_mul f,map_mul jetConstant,eq];ring
      _ = φ (jetConstant (a*b)*N) := by rw [map_mul φ,c]
  have dv:N∣A*B:=prod ▸ dvd_mul_left _ _
  have descend {D:R[X][X]} {t:R} {T:(FractionRing R)[X][X]} (nz:t≠0)
      (cleared:φ D=jetConstant (f t)*T) (div:N∣D) : φ N∣T := by
    have h:=map_dvd φ div
    rw [cleared] at h
    have unit:IsUnit (jetConstant (f t):(FractionRing R)[X][X]):=
      isUnit_C.mpr (isUnit_C.mpr ((map_ne_zero_iff f fi).mpr nz).isUnit)
    exact (associated_unit_mul_left _ _ unit).dvd_iff_dvd_right.mp h
  rcases pr.dvd_or_dvd dv with left|right
  · exact Or.inr (other_unit hn eq (descend an hA left))
  · exact Or.inl (other_unit hn (eq.trans (mul_comm ..)) (descend bn hB right))

structure Model {h} {D:PoleData h} (Crt:CRTLift D) (N:Jet) where
  raw : RawSource
  primitive : raw.IsPrimitive
  c : SeedField
  unit_c : c≠0
  eq : doubleMap evalRaw raw=jetConstant c*specialized Crt N

theorem exists_model {h} {D:PoleData h} (Crt:CRTLift D) {N:Jet} (irr:Irreducible N)
    (slope:0<N.natDegree) : Nonempty (Model Crt N) := by
  let f:=algebraMap Seeds SeedField
  obtain ⟨a,b,u,d,an,form⟩:=K1_14_1_4.specialized_affine_form Crt
  let T:=PadeChart.chart a b u d
  let eqv:=AlgEquiv.ofBijective T (PadeChart.chart_equiv a b u d an)
  have chart:specialized Crt N=T (doubleMap f N) := by
    have id:=RingHom.congr_fun form N
    change specialized Crt N=_ at id
    rw [id]
    change _ = (K1_14_1_4.substitute (RingHom.id SeedField) _ _).comp (doubleMap f) N
    rw [K1_14_1_4.substitute_map,RingHom.id_comp]
  have generic:Irreducible (doubleMap f N):=generic_prime (R:=Seeds) (N:=N) irr.prime slope
  have image:Irreducible (specialized Crt N) := by rw [chart];exact (MulEquiv.irreducible_iff eqv).mpr generic
  have pos:(specialized Crt N).natDegree≠0:=by rw [(K1_14_1_4.specialized_leading Crt irr.ne_zero).1];exact slope.ne'
  obtain ⟨G,c,prim,unit,id⟩:=PadeIntegralGraph.raw_model _ (image.isPrimitive pos)
  exact ⟨⟨G,prim,c,unit,id⟩⟩

theorem Model.physical_support {h W t:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} {Crt:CRTLift D}
    {N:Jet} (M:Model Crt N) (word:K1.I→K1_14.L) {s:K1_14.Shape} {P:K1_14_1.Source} {Q:Jet}
    (member:P∈K1_14_1.complete Crt word s W) (div:centerEval P=N^t*Q) (j i:ℕ)
    (nz:((specialized Crt Q).coeff j).coeff i≠0) :
    (131071-h)*i+(131071-h-1)*j+t*RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw≤W := by
  obtain ⟨R,rawEq,bounded⟩:=P0_10_1.complete_raw_bounded hp hl Crt word member
  let block:=evalRaw ((K1_14_1.rawBlock D)^(s.B+s.J))
  have blockUnit:IsUnit (jetConstant block:SeedField[X][X]) :=
    isUnit_C.mpr (isUnit_C.mpr (by
      dsimp only [block];rw [map_pow];exact (pow_ne_zero _ (K1_14_1_4.evalRaw_block_ne_zero D)).isUnit))
  have val:=K1_14_1_4.specialized_center Crt P
  rw [div,map_mul,map_pow,rawEq,map_mul] at val
  have pole:doubleMap evalRaw (jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J)))=jetConstant block := by
    simp only [doubleMap,jetConstant,coe_mapRingHom,Polynomial.map_C,RingHom.comp_apply];rfl
  rw [pole] at val
  have unit:IsUnit (jetConstant M.c:SeedField[X][X]) := isUnit_C.mpr (isUnit_C.mpr M.unit_c.isUnit)
  have gv:(doubleMap evalRaw M.raw)^t∣doubleMap evalRaw R := by
    rw [M.eq,mul_pow]
    apply (associated_unit_mul_left _ _ blockUnit).dvd_iff_dvd_right.mp
    exact (associated_unit_mul_left _ _ (unit.pow t)).dvd.trans ⟨_,val.symm⟩
  obtain ⟨S,id⟩:=PadeRawField.integral_power evalRaw PadeRawField.eval_injective M.primitive t gv
  have mapped:doubleMap evalRaw M.raw≠0:=(map_ne_zero_iff (doubleMap evalRaw)
    (map_injective _ (map_injective _ PadeRawField.eval_injective))).mpr M.primitive.ne_zero
  have sn:specialized Crt N≠0:=by intro z;apply mapped;rw [M.eq,z,mul_zero]
  rw [id,map_mul,map_pow,M.eq,mul_pow] at val
  have same:specialized Crt Q=jetConstant (block*M.c^t)*doubleMap evalRaw S := by
    apply mul_left_cancel₀ (pow_ne_zero t sn)
    calc
      _ = _ := val
      _ = _ := by rw [map_mul jetConstant,map_pow jetConstant];ring
  have nonzero:(S.coeff j).coeff i≠0 := by
    intro z;apply nz
    rw [same]
    simp only [jetConstant,RingHom.comp_apply,coeff_C_mul,doubleMap,coe_mapRingHom,coeff_map,z,map_zero,mul_zero]
  have nonS:S≠0:=by intro z;exact nonzero (by simp [z])
  have paid:=(RawPhysicalDegree.bounded_iff ..).mp bounded
  rw [id,RawPhysicalDegree.weight_product _ _ (pow_ne_zero t M.primitive.ne_zero) nonS] at paid
  have pw:RawPhysicalDegree.weight (131071-h) (131071-h-1) (M.raw^t)=
      t*RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by simp [RawPhysicalDegree.weight,natDegree_pow]
  rw [pw] at paid
  have own:=(RawPhysicalDegree.bounded_iff (131071-h) (131071-h-1) _ S).mpr le_rfl
  have last:=own j i ((S.coeff j).coeff i).natDegree (leadingCoeff_ne_zero.mpr nonzero)
  omega


def Model.mul {h} {D:PoleData h} {Crt:CRTLift D} {A B:Jet} (left:Model Crt A) (right:Model Crt B) :
    Model Crt (A*B) where
  raw:=left.raw*right.raw
  primitive:=by
    let := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=K1_14_1.SeedField[X][X])
    let := UniqueFactorizationMonoid.toNormalizedGCDMonoid K1_14_1.SeedField[X][X]
    exact left.primitive.mul right.primitive
  c:=left.c*right.c
  unit_c:=mul_ne_zero left.unit_c right.unit_c
  eq:=by rw [map_mul,left.eq,right.eq,map_mul jetConstant,map_mul];ring
end
end Research6966.HelperPhysicalModel

end Merged_R6966ProofHelperPhysicalModel

-- merged module R6966ProofPadeConcentration
section Merged_R6966ProofPadeConcentration

set_option Elab.async false

namespace Research6966.PadeConcentration
open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift RawSource jetConstant centerEval)
open K1_14_1_4 (doubleMap specialized)
open K1_14_3 (SeedClosure SeedField Parent Surface fibreRow)
open PadeRank (Plane)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev extField:=algebraMap SeedField E

/-- One primitive integral physical polynomial for the descended graph
at this CRT chart. Its choice precedes the choice of bank, row and cutoff. -/
structure Model {h} {D:PoleData h} (Crt:CRTLift D) (G:Pade.Row SeedField) where
  raw : RawSource
  primitive : raw.IsPrimitive
  transform : Plane E →ₐ[E] Plane E
  scalar : E
  nonzero : scalar≠0
  equation : doubleMap PadeRawField.rawField raw = jetConstant scalar*transform ((G.map extField).polynomial)
  onRows : ∀ P:Jet, transform (fibreRow P)=doubleMap extField (specialized Crt P)
  leading : ∀ {P:Plane E},P≠0 → (transform P).natDegree=P.natDegree ∧
    (transform P).leadingCoeff.natDegree=P.leadingCoeff.natDegree ∧ transform P≠0

theorem exists_model {h} {D:PoleData h} (Crt:CRTLift D) {G:Pade.Row SeedField} (gp:G.primitive) :
    Nonempty (Model Crt G) := by
  obtain ⟨a,b,u,d,ne,form⟩:=K1_14_1_4.specialized_affine_form Crt
  let f:=extField
  let T:=PadeChart.chart (f a) (f b) (f u) (f d)
  let T₀:=PadeChart.chart a b u d
  obtain ⟨g,c,prim,cn,eq⟩:=PadeIntegralGraph.raw_model (T₀ G.polynomial)
    (PadeChart.chart_graph_primitive a b u d ne gp)
  refine ⟨⟨g,prim,T,f c,(map_ne_zero f).mpr cn,?_,?_,?_⟩⟩
  · have mapped:=congrArg (doubleMap f) eq
    rw [map_mul] at mapped
    have lhs:doubleMap f (doubleMap K1_14_1_4.evalRaw g)=doubleMap PadeRawField.rawField g := by
      ext j i;simp only [doubleMap,coe_mapRingHom,coeff_map,PadeRawField.rawField,RingHom.comp_apply];rfl
    have unit:doubleMap f (jetConstant c)=jetConstant (f c) := by
      simp only [jetConstant,doubleMap,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C]
    have mappedGraph : doubleMap f G.polynomial=(G.map f).polynomial:=by
      simp only [Pade.Row.polynomial,Pade.Row.map,doubleMap,coe_mapRingHom,Polynomial.map_C,
        Polynomial.map_X,map_sub,map_mul]
    have natural:=PadeFiltered.base_change (RingHom.id SeedField) f a b u d
    rw [RingHom.comp_id] at natural
    have commute:=RingHom.congr_fun natural G.polynomial
    change T (doubleMap f G.polynomial)=doubleMap f (T₀ G.polynomial) at commute
    rw [mappedGraph] at commute
    rwa [lhs,unit,←commute] at mapped
  · intro P
    change T.toRingHom.comp (doubleMap (f.comp (algebraMap K1_14.Seeds SeedField))) P =
      (doubleMap f).comp (specialized Crt).toRingHom P
    rw [form,PadeFiltered.base_change]
  · intro P pn
    exact K1_14_1_4.affine_leading (RingHom.id E) Function.injective_id ((map_ne_zero f).mpr ne)
      (b:=f b) (C (f u)*Polynomial.X+C (f d)) pn

/-- Every actual complete source has an integral quotient with the raw
physical weight reduced by the full rounded number of forced powers. -/
theorem Model.quotient {h A W r:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    {Crt:CRTLift D} {G:Pade.Row SeedField} (m:Model Crt G) (gp:G.primitive)
    (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:r+1<K1.p) (cut:W+2*h*r<s.m*A)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    (ys:Finset E) (v:E→E)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ (G.map extField).err v y=0)
    (many:2*G.graphDegree-1<ys.card) (b:ℕ) (bound:min s.B ((W+s.J)/(131071-h))≤b)
    {P:K1_14_1.Source} (member:P∈KoalaRect.rectComplete Crt word s W U) :
    let t:=Pade.layers G.graphDegree ys.card b s.J (r+1)
    ∃ Q:RawSource,K1_14_1.forward Crt P=jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J))*(m.raw^t*Q) ∧
      K1_14_1_4.Bounded (131071-h) (131071-h-1) (W-t*RawPhysicalDegree.weight (131071-h) (131071-h-1) m.raw) Q := by
  classical
  let t:=Pade.layers G.graphDegree ys.card b s.J (r+1)
  have cMem:centerEval P∈KoalaRect.rectEvaluated Crt word s W U:=Submodule.subset_span ⟨P,member,rfl⟩
  have inBank:fibreRow (centerEval P)∈PadeBankRank.rows Crt word s W U:=
    Submodule.subset_span ⟨centerEval P,cMem,rfl⟩
  have fieldPow:=PadeFiltered.forced_bank_layers hp hl Crt word U fits small cut geo pass ys v
    ((G.primitive_map extField).mpr gp) sheets (by rwa [Pade.Row.degree_map]) b bound inBank
  rw [Pade.Row.degree_map] at fieldPow
  change (G.map extField).polynomial^t ∣ fibreRow (centerEval P) at fieldPow
  have transformed:=map_dvd m.transform fieldPow
  rw [map_pow,m.onRows] at transformed
  apply PadeRawField.quotient_of_fibre_power hp hl Crt word member.1 m.primitive t
  have unit:IsUnit (jetConstant m.scalar:Plane E):=isUnit_C.mpr (isUnit_C.mpr m.nonzero.isUnit)
  rw [m.equation,mul_pow]
  exact (associated_unit_mul_left _ _ (unit.pow t)).dvd.trans transformed

end
end Research6966.PadeConcentration

end Merged_R6966ProofPadeConcentration

-- merged module R6966ProofPadeNativeQuotient
section Merged_R6966ProofPadeNativeQuotient

set_option Elab.async false

namespace Research6966.PadeNativeQuotient
open Polynomial Finset Module
open K1_14 (FX Jet Seeds L Shape)
open K1_14_1 (jetConstant PoleData CRTLift centerEval)
open K1_14_1_4 (doubleMap)
open K1_14_3 (SeedField SeedClosure fibreRow OrderAt Parent Surface)
open K1_14_2_2_2_1 (seedVariables coeff_seedVariables seedVariables_injective)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 18
set_option backward.isDefEq.respectTransparency false

private abbrev f:=algebraMap SeedField SeedClosure

def axis (P:Jet) (z:Fin 2) := (seedVariables P).degreeOf z

theorem axis_le (P:Jet) (z:Fin 2) (U:ℕ) :
    axis P z≤U ↔ ∀ j i,((P.coeff j).coeff i).degreeOf z≤U := by
  constructor
  · intro cap j i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    apply MvPolynomial.degreeOf_le_iff.mp cap e (MvPolynomial.mem_support_iff.mpr ?_)
    intro zero
    let d:Fin 2→₀ℕ:=Finsupp.equivFunOnFinite.symm ![j,i]
    have gone:=congrArg (fun p:MvPolynomial (Fin 2) FX=>p.coeff d) zero
    rw [coeff_seedVariables,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at gone
    exact (MvPolynomial.mem_support_iff.mp he) gone
  · intro cap
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    obtain ⟨d,hd⟩ : ∃ d,((seedVariables P).coeff e).coeff d≠0 := by
      by_contra! none
      exact (MvPolynomial.mem_support_iff.mp he) (MvPolynomial.ext _ _ (fun d=>by rw [none,AddMonoidAlgebra.coeff_zero];rfl))
    rw [coeff_seedVariables] at hd
    exact MvPolynomial.degreeOf_le_iff.mp (cap (d 0) (d 1)) e (MvPolynomial.mem_support_iff.mpr hd)

theorem axis_mul {A B:Jet} (an:A≠0) (bn:B≠0) (z:Fin 2) :
    axis (A*B) z=axis A z+axis B z := by
  unfold axis
  rw [map_mul,MvPolynomial.degreeOf_mul_eq ((map_ne_zero_iff _ seedVariables_injective).mpr an)
    ((map_ne_zero_iff _ seedVariables_injective).mpr bn)]

theorem axis_pow {A:Jet} (an:A≠0) (z:Fin 2) (t:ℕ) : axis (A^t) z=t*axis A z := by
  induction t with
  | zero=>simp [axis]
  | succ t ih=>rw [pow_succ,axis_mul (pow_ne_zero _ an) an,ih,Nat.succ_mul]

/-- Primitive native seed polynomial defining the descended graph. -/
structure Native (G:Pade.Row SeedField) where
  poly : Jet
  primitive : poly.IsPrimitive
  scalar : SeedClosure
  nonzero : scalar≠0
  eq : fibreRow poly=jetConstant scalar*(G.map f).polynomial

theorem exists_native {G:Pade.Row SeedField} (gp:G.primitive) : Nonempty (Native G) := by
  obtain ⟨H,c,prim,cn,eq⟩:=PadeIntegralGraph.native_model G.polynomial (G.polynomial_primitive gp)
  refine ⟨⟨H,prim,f c,(map_ne_zero f).mpr cn,?_⟩⟩
  have mapped:=congrArg (doubleMap f) eq
  have back:doubleMap f (doubleMap (algebraMap Seeds SeedField) H)=fibreRow H := by
    ext j i
    simp only [doubleMap,fibreRow,coe_mapRingHom,coeff_map,K1_14_3.seedGeneric,RingHom.comp_apply]
  rw [back,map_mul] at mapped
  simpa only [doubleMap,Pade.Row.polynomial,Pade.Row.map,jetConstant,coe_mapRingHom,
    Polynomial.map_C,Polynomial.map_X,map_mul,map_sub,RingHom.comp_apply] using mapped

theorem Native.divides {G:Pade.Row SeedField} (N:Native G) {P:Jet} {t:ℕ}
    (fieldPower:(G.map f).polynomial^t ∣ fibreRow P) : N.poly^t∣P := by
  have unit:IsUnit (jetConstant N.scalar:SeedClosure[X][X]) := isUnit_C.mpr (isUnit_C.mpr N.nonzero.isUnit)
  apply PadeRawField.integral_power K1_14_3.seedGeneric
    (f.injective.comp (IsFractionRing.injective Seeds SeedField)) N.primitive t
  change fibreRow N.poly^t ∣ fibreRow P
  rw [N.eq,mul_pow]
  exact (associated_unit_mul_left _ _ (unit.pow t)).dvd.trans fieldPower

theorem Native.remaining_axis {G:Pade.Row SeedField} (N:Native G) {P Q:Jet} (qn:Q≠0) (t:ℕ)
    (eq:P=N.poly^t*Q) (U:Fin 2→ℕ) (bound:∀ j i z,((P.coeff j).coeff i).degreeOf z≤U z) :
    ∀ j i z,((Q.coeff j).coeff i).degreeOf z≤U z-t*axis N.poly z := by
  intro j i z
  have cap:axis P z≤U z:=(axis_le ..).mpr (fun j i=>bound j i z)
  rw [eq,axis_mul (pow_ne_zero _ N.primitive.ne_zero) qn,axis_pow N.primitive.ne_zero] at cap
  exact (axis_le ..).mp (by omega : axis Q z≤U z-t*axis N.poly z) j i

private theorem strip_any (G:Pade.Row SeedClosure) (gp:G.primitive) (R:SeedClosure[X][X]) (y v:SeedClosure)
    (k:ℕ) (h:G.polynomial*R∈(K1_14_3.fibrePoint y v)^(k+1)) : R∈(K1_14_3.fibrePoint y v)^k := by
  by_cases onG:G.a.eval y*v=G.b.eval y
  · have regular:G.a.eval y≠0 := by
      intro nz
      obtain ⟨l,w,bez⟩:=gp.2
      have bad:=congrArg (eval y) bez
      simp [←onG,nz] at bad
    exact PadeJetOrder.strip G.a G.b R y v k regular onG h
  · exact Ideal.pow_le_pow_right (by omega : k≤k+1) (PadeJetOrder.strip_off G.a G.b R y v (k+1) onG h)

theorem Native.remaining_order {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    {P Q:Jet} {q:Surface} (t k:ℕ) (eq:P=N.poly^t*Q) (ord:OrderAt q P k) : OrderAt q Q (k-t) := by
  intro y v fiber
  have whole:=ord y v fiber
  have mapped:fibreRow P=(jetConstant N.scalar)^t*((G.map f).polynomial^t*fibreRow Q) := by
    change doubleMap K1_14_3.seedGeneric P=_
    rw [eq,map_mul,map_pow]
    change (fibreRow N.poly)^t*fibreRow Q=_
    rw [N.eq,mul_pow,mul_assoc]
  rw [mapped] at whole
  have unit:IsUnit (jetConstant N.scalar:SeedClosure[X][X]) := isUnit_C.mpr (isUnit_C.mpr N.nonzero.isUnit)
  have bare:(G.map f).polynomial^t*fibreRow Q∈(K1_14_3.fibrePoint y v)^k := by
    obtain ⟨w,ew⟩:=unit.pow t
    rw [←ew] at whole
    have m:=((K1_14_3.fibrePoint y v)^k).mul_mem_left (↑w⁻¹) whole
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using m
  clear whole mapped eq ord
  induction t generalizing k with
  | zero=>simpa using bare
  | succ t ih=>
    cases k with
    | zero=>simp
    | succ k=>
      rw [pow_succ' (G.map f).polynomial t,mul_assoc] at bare
      have next:=strip_any _ ((G.primitive_map f).mpr gp) _ y v k bare
      simpa only [Nat.add_sub_add_right] using ih k next

end
end Research6966.PadeNativeQuotient

end Merged_R6966ProofPadeNativeQuotient
