import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 16
namespace Research6966.Tri110
noncomputable section
open Finset Polynomial
open K1_14 (L FX Jet Seeds)
open K1_14_1
open K1_14_1_4 (specialized doubleMap evalRaw)
open scoped Polynomial
open K1_14_1_4 (substitute)
section
variable {R : Type*} [CommRing R]
private def tri (a b u d:R) : R[X][X]→+*R[X][X] :=
  substitute (RingHom.id R) (C (C a*Polynomial.X+C b)) (C (C a)*Polynomial.X+C (C u*Polynomial.X+C d))
private theorem tri_const (a b u d x:R) : tri a b u d (jetConstant x) = jetConstant x := by
  simp [tri,jetConstant,substitute]
private theorem unshift (b d:R) : (tri 1 (-b) 0 (-d)).comp (tri 1 b 0 d)=RingHom.id R[X][X] := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a; simp [tri,substitute,jetConstant]
    · simp [tri,substitute,jetConstant]
  · simp [tri,substitute,jetConstant]
private theorem reverse (a b u d:R) :
    (tri a 0 (-u) 0).comp (tri a b u d) = (tri (a^2) 0 0 0).comp (tri 1 b 0 d) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c; simp [tri,substitute,jetConstant]
    · simp [tri,substitute,jetConstant]; ring
  · simp [tri,substitute,jetConstant]; ring

private def stretch (a:R): R[X]→+*R[X] :=eval₂RingHom C (C a*Polynomial.X)
private theorem stretch_apply (a:R) (P:R[X]) (i:ℕ) :
    (stretch a P).coeff i = a^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial j c =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    have ca : stretch a (C c) = C c := by simp [stretch]
    have x : stretch a Polynomial.X = C a*Polynomial.X := by simp [stretch]
    rw [ca,x,mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i;ring
    · ring

private theorem scale_eq (a:R) :
    tri a 0 0 0 = (stretch (C a)).comp (mapRingHom (stretch a)) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c; simp [tri,substitute,jetConstant,stretch]
    · simp [tri,substitute,jetConstant,stretch]
  · simp [tri,substitute,jetConstant,stretch]
private theorem scale_coeff (P:R[X][X]) (a:R) (i j:ℕ) :
    ((tri a 0 0 0 P).coeff j).coeff i = a^(i+j)*(P.coeff j).coeff i := by
  rw [scale_eq,RingHom.comp_apply,stretch_apply,coe_mapRingHom,coeff_map,
      ←map_pow,coeff_C_mul,stretch_apply,pow_add]
  ring

private theorem recover (P:R[X][X]) (a b u d g:R) (m:ℕ)
    (bound:∀j i:ℕ,m < i+j → ((tri 1 b 0 d P).coeff j).coeff i=0)
    (dv:jetConstant g ∣ tri a b u d P) :
    jetConstant g ∣ jetConstant (a^(2*m))*P := by
  have z:=map_dvd (tri a 0 (-u) 0) dv
  rw [tri_const,←RingHom.comp_apply,reverse,RingHom.comp_apply] at z
  have step:jetConstant g ∣ jetConstant (a^(2*m))*tri 1 b 0 d P:=by
    simp only [jetConstant,RingHom.comp_apply,C_dvd_iff_dvd_coeff] at z ⊢
    intro j i
    rw [coeff_C_mul,coeff_C_mul]
    by_cases ok:i+j≤m
    · have h:=z j i
      rw [scale_coeff,←pow_mul] at h
      exact h.trans (mul_dvd_mul_right (pow_dvd_pow a (Nat.mul_le_mul_left 2 ok)) _)
    · rw [bound j i (by omega),mul_zero];exact dvd_zero _
  have endstep:=map_dvd (tri 1 (-b) 0 (-d)) step
  rw [tri_const,map_mul,tri_const,←RingHom.comp_apply,unshift] at endstep
  exact endstep
end
open PhysicalPrimitiveCoeffs (rawCoeff)
open GlobalPrimitive (lift_clear)
private abbrev Kx:=SeedField[X]
private abbrev Plane:=K1_14_3.SeedField[X][X]
private def rawNative : Source →+* RawSource :=doubleMap rawCoeff
private theorem injN : Function.Injective rawCoeff :=
  Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)

private theorem degreeN (P:Source) : (rawNative P).natDegree=P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ injN) P

private theorem primeN (P:Source) (hp:Prime P) (pos:0<P.natDegree) :
    Prime (rawNative P) := by
  refine GlobalPrimitive.prime_image rawNative
    (Polynomial.map_injective _ (Polynomial.map_injective _ injN))
    (lift_clear _ (lift_clear _ PhysicalPrimitiveCoeffs.raw_clears)) hp ?_
  intro hu
  obtain ⟨c,_,ch⟩:=Polynomial.isUnit_iff.mp hu
  have hh:=degreeN P
  rw [←ch,natDegree_C] at hh
  omega

private theorem native_apply {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (P:Source):
    forward Crt P=tri (rawBlock D) (crtPolynomial Crt) (rawBlock D).derivative (crtPolynomial Crt).derivative (rawNative P) := by
  rw [K1_14_1_4.forward_apply]
  unfold rawNative tri
  rw [←RingHom.comp_apply,K1_14_1_4.substitute_map]
  simp only [RingHom.comp_apply,map_add,map_mul,K1_14_1_4.rawOrdinate,K1_14_1_4.rawVelocity,
    K1_14_1_4.ordinate,jetConstant,add_assoc]
  rfl

private theorem translated (P:Source) (nz:P≠0)
    (bound:∀ j i:ℕ,P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (b d:Kx) :
    ∀ j i:ℕ,P.natDegree < i+j → ((tri 1 b 0 d (rawNative P)).coeff j).coeff i = 0 := by
  have ei:=PadeRawField.eval_injective
  let e:=doubleMap evalRaw
  have ei' : Function.Injective e:=Polynomial.map_injective _ (Polynomial.map_injective _ ei)
  have ni : Function.Injective rawNative := Polynomial.map_injective _ (Polynomial.map_injective _ injN)
  have n:e (rawNative P)≠0:= (map_ne_zero_iff _ ei').mpr ((map_ne_zero_iff _ ni).mpr nz)
  have box : e (rawNative P)∈PadeRank.box _ (P.natDegree+1) (P.natDegree+1):=by
    apply (PadeRank.mem_box n).mpr
    constructor
    · apply Nat.lt_succ_iff.mpr
      apply (Pade.totalJet_le _ _).mpr
      intro j i hi
      by_contra! h
      apply hi; simp only [e,rawNative,doubleMap,coe_mapRingHom,coeff_map,bound j i h,map_zero]
    · have eq:(e (rawNative P)).natDegree=(rawNative P).natDegree:=
        Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ ei) _
      rw [eq,degreeN];omega
  have ident : e.comp (tri 1 b 0 d) =
      (PadeChart.chart 1 (evalRaw b) 0 (evalRaw d)).toRingHom.comp e := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x;simp [e,tri,PadeChart.chart,substitute,jetConstant,doubleMap]
      · simp [e,tri,PadeChart.chart,substitute,jetConstant,doubleMap]
    · simp [e,tri,PadeChart.chart,substitute,jetConstant,doubleMap]
  have z:=PadeChart.chart_box 1 (evalRaw b) 0 (evalRaw d) _ _ box
  have val:=RingHom.congr_fun ident (rawNative P)
  change e (tri 1 b 0 d (rawNative P))=PadeChart.chart _ _ _ _ _ at val
  rw [←val] at z
  intro j i h
  by_contra ne
  have v:((e (tri 1 b 0 d (rawNative P))).coeff j).coeff i≠0:=by
    simpa only [e,doubleMap,coe_mapRingHom,coeff_map,map_ne_zero_iff _ ei] using ne
  have nc:e (tri 1 b 0 d (rawNative P))≠0:=by intro he;rw [he] at v;simp at v
  have out:=(PadeRank.mem_box nc).mp z
  exact h.not_ge ((Pade.totalJet_le _ _).mp (Nat.lt_succ_iff.mp out.1) j i v)
private theorem extractScalar {A:RawSource}
    (hu:IsUnit (doubleMap evalRaw A)) : ∃ c:Kx, A=jetConstant c:=by
  obtain ⟨d,_,eq⟩:=GlobalPrimitive.unit_constant hu
  let c:Kx:=(A.coeff 0).coeff 0
  have hc : evalRaw c=d := by
    have e:=congrArg (fun q:Plane=>(q.coeff 0).coeff 0) eq
    simpa only [doubleMap,jetConstant,coe_mapRingHom,coeff_map,RingHom.comp_apply,coeff_C_zero] using e
  have inj:Function.Injective (doubleMap evalRaw):=Polynomial.map_injective _ (Polynomial.map_injective _ PadeRawField.eval_injective)
  refine ⟨c,inj ?_⟩
  rw [eq]
  simp only [doubleMap,jetConstant,coe_mapRingHom,RingHom.comp_apply,Polynomial.map_C,hc]

private theorem rawdiv {G Q:RawSource} (gp:G.IsPrimitive) (dv:doubleMap evalRaw G∣doubleMap evalRaw Q):G∣Q:=by
  have tmp:=PadeRawField.integral_power evalRaw PadeRawField.eval_injective gp 1
    (show doubleMap evalRaw G^1∣doubleMap evalRaw Q from by simpa only [pow_one] using dv)
  simpa only [pow_one] using tmp
private theorem injEval : Function.Injective (doubleMap evalRaw):=
  Polynomial.map_injective _ (Polynomial.map_injective _ PadeRawField.eval_injective)

private theorem extract {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {G:Jet} (T:HelperPhysicalModel.Model Crt G)
    {P:Source} (rel:Associated (centerEval P) G):
    ∃ c:Kx, c≠0 ∧ forward Crt P=jetConstant c*T.raw:=by
  let e:=doubleMap evalRaw
  have unit:IsUnit (jetConstant T.c:Plane):=isUnit_C.mpr (isUnit_C.mpr T.unit_c.isUnit)
  have ass:Associated (e T.raw) (e (forward Crt P)):=by
    dsimp [e]
    rw [T.eq,←K1_14_1_4.specialized_center]
    exact (associated_unit_mul_left _ _ unit).trans ((rel.map (specialized Crt).toRingHom).symm)
  obtain ⟨A,eq⟩:=rawdiv T.primitive ass.dvd
  have ne:e T.raw≠0:=(map_ne_zero_iff _ injEval).mpr T.primitive.ne_zero
  have hu:IsUnit (e A):=by
    obtain ⟨v,hv⟩:=ass
    rw [eq,map_mul] at hv
    exact (mul_left_cancel₀ ne hv) ▸ v.isUnit
  obtain ⟨c,hc⟩:=extractScalar hu
  refine ⟨c,?_,by rw [eq,hc,mul_comm]⟩
  intro z
  rw [hc,z,map_zero,map_zero] at hu
  exact not_isUnit_zero hu

private theorem pole_cancel {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {G:Jet} (T:HelperPhysicalModel.Model Crt G)
    (Q:RawSource) (n:ℕ)
    (dv:jetConstant ((rawBlock D)^n)∣T.raw*Q) :
    jetConstant ((rawBlock D)^n)∣Q := by
  let e:=doubleMap evalRaw
  let r:RawSource:=jetConstant ((rawBlock D)^n)
  have hu:IsUnit (e r):=by
    have nz:=K1_14_1_4.evalRaw_block_ne_zero D
    simp only [r,e,jetConstant,doubleMap,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C,map_pow]
    exact (isUnit_C.mpr (isUnit_C.mpr nz.isUnit)).pow n
  obtain ⟨A,hA⟩:=dv
  have sub:e T.raw∣e r*e A:=by
    rw [←map_mul]
    change e T.raw∣ e (jetConstant ((rawBlock D)^n)*A)
    rw [←hA,map_mul];exact dvd_mul_right .. 
  have sub':e T.raw∣e A:=(associated_unit_mul_left _ _ hu).dvd_iff_dvd_right.mp sub
  obtain ⟨B,hB⟩:=rawdiv T.primitive sub'
  exact ⟨B,mul_left_cancel₀ T.primitive.ne_zero (by rw [hA,hB];ring)⟩
private theorem tri_top {R:Type*} [CommRing R] [IsDomain R]
    (P:R[X][X]) (pn:P≠0) (a b u d:R) (an:a≠0)
    (bd:∀i:ℕ,0 < i → (P.coeff P.natDegree).coeff i=0):
    ((tri a b u d P).coeff P.natDegree).coeff 0 =
      (P.coeff P.natDegree).coeff 0 * a^P.natDegree:=by
  let f:R[X]→+*R[X]:=eval₂RingHom C (C a*Polynomial.X+C b)
  let q:R[X][X]:=C (C a)*Polynomial.X+C (C u*Polynomial.X+C d)
  have he:tri a b u d=(eval₂RingHom C q).comp (mapRingHom f) :=by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x;simp [tri,f,substitute,jetConstant]
      · simp [tri,f,substitute,jetConstant]
    · simp [tri,q,substitute,jetConstant]
  let top:R:=(P.coeff P.natDegree).coeff 0
  have hc:P.leadingCoeff=C top:=by
    ext i
    by_cases hz:i=0
    · subst i;rw [coeff_C_zero];rfl
    · change (P.coeff P.natDegree).coeff i=_
      rw [bd i (Nat.pos_of_ne_zero hz),coeff_C,ite_eq_right hz]
  have hfn:f P.leadingCoeff=P.leadingCoeff:=by rw [hc];simp [f]
  have hf:f P.leadingCoeff≠0:=by rw [hfn];exact leadingCoeff_ne_zero.mpr pn
  have deg:(P.map f).natDegree=P.natDegree:=natDegree_map_eq_iff.mpr (Or.inl hf)
  have g : (C (C u*Polynomial.X+C d)).natDegree < (C (C a)*Polynomial.X).natDegree:= by
    rw [natDegree_C,natDegree_C_mul_X _ (C_ne_zero.mpr an)];decide
  have qd:q.natDegree=1:=(natDegree_add_eq_left_of_natDegree_lt g).trans (natDegree_C_mul_X _ (C_ne_zero.mpr an))
  have lc:q.leadingCoeff=C a:=by unfold q;rw [add_comm];exact (leadingCoeff_add_of_degree_lt (degree_lt_degree g)).trans (leadingCoeff_C_mul_X _)
  have body:tri a b u d P=(P.map f).comp q:=RingHom.congr_fun he P
  have eq:=coeff_comp_degree_mul_degree (p:=P.map f) (q:=q) (by omega)
  rw [deg,qd,mul_one,leadingCoeff_map_of_leadingCoeff_ne_zero _ hf,hfn,lc,hc,←map_pow,←map_mul] at eq
  rw [body,eq,coeff_C_zero]
theorem bills {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : K1_14.Jet}
    (T : HelperPhysicalModel.Model Crt G) (P : K1_14_1.Source)
    (hp : Prime P) (pos : 0 < P.natDegree)
    (bound : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (rel : Associated (K1_14_1.centerEval P) G) (w : ℕ) :
    ((P.coeff P.natDegree).coeff 0).natDegree + (w-1)*P.natDegree ≤
      RawPhysicalDegree.weight w (w-1) T.raw + 2*h*P.natDegree ∧
    ∀ (Q : K1_14_1.Source) (n : ℕ),
      (jetConstant ((rawBlock D)^n) : RawSource) ∣ forward Crt (P*Q) →
      (jetConstant ((rawBlock D)^n) : RawSource) ∣
        (jetConstant ((rawBlock D)^(2*P.natDegree)) : RawSource) * forward Crt Q := by
  obtain ⟨c,cn,eq⟩:=extract T rel
  let H:=rawBlock D
  have hn:H≠0:= (K1_14_1_4.rawBlock_monic D).ne_zero
  have hg:H.natDegree=2*h:=K1_14_1_4.rawBlock_degree D
  have hc : c ∣ H^(2*P.natDegree):=by
    have p0:jetConstant c ∣ forward Crt P := ⟨T.raw,eq⟩
    rw [native_apply] at p0
    have cp := recover (rawNative P) H (crtPolynomial Crt) H.derivative
      (crtPolynomial Crt).derivative c P.natDegree (translated P hp.ne_zero bound _ _) p0
    obtain ⟨B,hB⟩:=cp
    have rd:rawNative P∣jetConstant c * B :=by rw[←hB];exact dvd_mul_left _ _
    have np : ¬rawNative P ∣ jetConstant c :=by
      intro dv
      have le:=natDegree_le_of_dvd dv (show (jetConstant c:RawSource)≠0 from C_ne_zero.mpr (C_ne_zero.mpr cn))
      rw [degreeN] at le
      change P.natDegree ≤ (C (C c)).natDegree at le
      rw [natDegree_C] at le
      omega
    obtain ⟨b,hb⟩:=((primeN P hp pos).dvd_or_dvd rd).resolve_left np
    have hdiv:jetConstant (H^(2*P.natDegree)) = (jetConstant c:RawSource)*b:=by
      apply mul_right_cancel₀ (primeN P hp pos).ne_zero
      rw[hB,hb];ring
    have cdiv: (C (C c):RawSource)∣ C (C (H^(2*P.natDegree))) := ⟨b,hdiv⟩
    have z:=(C_dvd_iff_dvd_coeff _ _).mp cdiv 0
    rw[coeff_C_zero] at z
    have t:=(C_dvd_iff_dvd_coeff _ _).mp z 0
    simpa only [coeff_C_zero] using t
  constructor
  · have hd : c.natDegree ≤ 4*h*P.natDegree :=by
      have z:=natDegree_le_of_dvd hc (pow_ne_zero _ hn)
      rw [natDegree_pow,hg] at z
      exact z.trans_eq (by ring)
    let d:=P.natDegree
    let A:SeedPoly[X]:=(P.coeff d).coeff 0
    have an:A≠0:=by
      intro az
      apply (leadingCoeff_ne_zero.mpr hp.ne_zero)
      ext i : 2
      by_cases i0:i=0
      · subst i;rw[coeff_zero]; exact az
      rw [coeff_zero];exact bound P.natDegree i (by omega)
    have bd:∀i:ℕ,0 < i → ((rawNative P).coeff (rawNative P).natDegree).coeff i=0:=by
      intro i hi
      rw[degreeN]
      simp only[rawNative,doubleMap,coe_mapRingHom,coeff_map,bound P.natDegree i (by omega),map_zero]
    have ht:=tri_top (rawNative P) (primeN P hp pos).ne_zero H (crtPolynomial Crt)
      H.derivative (crtPolynomial Crt).derivative hn bd
    rw [degreeN,←native_apply,eq] at ht
    let b :=(T.raw.coeff d).coeff 0
    have id:c*b= rawCoeff A * H^d := by
      change ((C (C c)*T.raw).coeff d).coeff 0=_ at ht
      rw[coeff_C_mul,coeff_C_mul] at ht
      simp only[rawNative,doubleMap,coe_mapRingHom,coeff_map] at ht
      exact ht
    have rn:rawCoeff A≠0:=(map_ne_zero_iff _ injN).mpr an
    have bn:b≠0:=right_ne_zero_of_mul (show c*b≠0 by rw[id];exact mul_ne_zero rn (pow_ne_zero d hn))
    have ed:=congrArg Polynomial.natDegree id
    have adeg:(rawCoeff A).natDegree=A.natDegree:=natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
    rw [natDegree_mul cn bn,natDegree_mul rn (pow_ne_zero d hn),adeg,natDegree_pow,hg] at ed
    have hpv := (RawPhysicalDegree.bounded_iff w (w-1) _ T.raw).mpr le_rfl d 0 b.natDegree
      (show b.coeff b.natDegree≠0 from leadingCoeff_ne_zero.mpr bn)
    rw[Nat.mul_zero,Nat.add_zero] at hpv
    change A.natDegree+(w-1)*d ≤ _ + 2*h*d
    change c.natDegree≤4*h*d at hd
    rw [show d*(2*h)=2*h*d by ring] at ed
    rw [show 4*h*d=2*h*d+2*h*d by ring] at hd
    omega
  · intro Q n dv
    rw [map_mul,eq,mul_comm (jetConstant c),mul_assoc] at dv
    have h0:=pole_cancel T _ n dv
    have hdv:(jetConstant c:RawSource)∣jetConstant ((rawBlock D)^(2*P.natDegree)):=_root_.map_dvd jetConstant hc
    exact h0.trans (mul_dvd_mul_right hdv (forward Crt Q))
end
end Research6966.Tri110
