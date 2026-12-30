import ProximityPrize.SubmissionLower.RevisedSky070

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Overlap
open Congruence Axis.Flank Germ Sheet
variable {P Q R : Panel} {d : Exp} {b w m n S h E : ℕ}

/-- The change of variables below makes the contact at a hit diagonal. -/
def diagonal : Panel →ₐ[L] Panel := bind₁ ![xVar*uVar,vVar-uVar,xVar,zVar]
def movedExp (d : Exp) := d + Finsupp.single 2 (2*d 0+d 1)
theorem moved_inj : Function.Injective movedExp := by
  intro d e h
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  simp [movedExp] at h₀ h₁
  unfold movedExp at h
  rw [h₀,h₁] at h
  exact add_right_cancel h
@[simp] theorem diagonal_x : diagonal xVar = xVar := bind₁_X_right ..
@[simp] theorem diagonal_u : diagonal uVar = xVar*uVar := bind₁_X_right ..
@[simp] theorem diagonal_v : diagonal vVar = vVar-uVar := bind₁_X_right ..
@[simp] theorem diagonal_z : diagonal zVar = zVar := bind₁_X_right ..
@[simp] theorem diagonal_C (c : L) : diagonal (MvPolynomial.C c) = MvPolynomial.C c :=
  bind₁_C_right ..
theorem diagonal_mono (d : Exp) (c : L) :
    diagonal (scale (monomial d c)) = monomial (movedExp d) c := by
  rw [movedExp,monomial_add_single,monomial4]
  simp only [map_mul,map_pow,map_add,scale_C,scale_u,scale_v,scale_x,scale_z,
    diagonal_C,diagonal_u,diagonal_v,diagonal_x,diagonal_z,
    show xVar*uVar+xVar*(vVar-uVar) = xVar*vVar by ring,mul_pow,pow_add,pow_mul]
  unfold xVar
  rw [← pow_mul,mul_comm 2 (d 0),pow_mul]
  ring
theorem contact_support (hs : xVar^m ∣ scale R) (hd : d ∈ R.support) :
    m ≤ d 2 + (2*d 0 + d 1) := by
  have h := map_dvd diagonal hs
  rw [map_pow,diagonal_x,R.as_sum,map_sum,map_sum] at h
  refine (show m ≤ movedExp d 2 from divide_iff.mp h _ (mem_support_iff.mpr ?_)).trans
    (by simp [movedExp])
  simp only [diagonal_mono]
  rw [coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  · exact mem_support_iff.mp hd
  intro e _ he
  rw [coeff_monomial,ite_eq_right (moved_inj.ne he)]

/-- Remove eight powers of the displacement from the hit. Terms of
smaller degree have sufficient powers of x and can be dropped. -/
def cut (d : Exp) := d - Finsupp.single 0 8
def peel : Panel →ₗ[L] Panel :=
  (MvPolynomial.basisMonomials (Fin 4) L).constr L
    (fun d => if 8 ≤ d 0 then monomial (cut d) 1 else 0)
theorem peel_mono (d : Exp) (a : L) :
    peel (monomial d a) = if 8 ≤ d 0 then monomial (cut d) a else 0 := by
  have ho : peel (monomial d 1) =
      if 8 ≤ d 0 then monomial (cut d) 1 else 0 := by
    simpa only [peel,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
        (fun d => if 8 ≤ d 0 then monomial (cut d) 1 else 0) d
  have he : monomial d a = a • (monomial d 1 : Panel) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,ho]
  split <;> simp [smul_monomial]
theorem peel_strip (hr : R ∈ strip b w S) :
    peel R ∈ strip (b-8) w S := by
  rw [R.as_sum,map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [peel_mono]
  split
  · rename_i h
    obtain ⟨hl,hw,hz⟩ := mem_strip.mp hr d hd
    refine mem_strip.mpr fun e he => ?_
    have he' := mem_support_iff.mp he
    rw [coeff_monomial] at he'
    split at he'
    · subst e
      simp [cut]
      omega
    contradiction
  exact Submodule.zero_mem _
theorem peel_mod (hs : xVar^m ∣ scale R) (hw : degreeOf 1 R ≤ w)
    (ht : w + 16 ≤ m) : xVar^2 ∣ R-uVar^8*peel R := by
  rw [R.as_sum,map_sum,mul_sum,← sum_sub_distrib]
  refine Finset.dvd_sum fun d hd => ?_
  rw [peel_mono]
  split
  · rename_i hd'
    have h : Finsupp.single (0 : Fin 4) 8 ≤ d := by
      intro i
      by_cases hi : i = 0
      · simpa [hi] using hd'
      simp [Finsupp.single_apply,Ne.symm hi]
    have he : cut d + Finsupp.single 0 8 = d := tsub_add_cancel_of_le h
    rw [mul_comm,← monomial_add_single,he,sub_self]
    exact dvd_zero _
  · rename_i hd'
    rw [mul_zero,sub_zero]
    have hv := degreeOf_le_iff.mp hw d hd
    have hm := contact_support hs hd
    rw [monomial4]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _

theorem peel_contact {A : Frame} {f : Polynomial L} {z : L} {l : ℕ}
    (hu : jdeg (peel (A.move R)) ≤ b)
    (hi : Ready (A.move P)) (hs : sample f z P = 0)
    (hm : ¬A.hit f z) (hd : (top (A.move P)).eval z ≠ 0)
    (hx : xVar^m ∣ A.shift R) (hw : degreeOf 1 (A.move R) ≤ w)
    (ht : w+16 ≤ m) (hl : l = 2)
    (hp : xVar^l ∣ scale (liftAt (top (A.move P)) (line (A.move P)) b (peel (A.move R)))) :
    (Polynomial.X - Polynomial.C A.α)^l ∣ sample f z R := by
  subst l
  apply remove_taylor
  rw [← moved]
  have hv := lift_contact (f := delta A f z) ((degree0 _).trans hu) hd
    (by rw [delta_zero]; exact residual_root hi hs hm) hp
  rw [A.shift_scale] at hx
  have he := map_dvd (sample (delta A f z) z) (peel_mod hx hw ht)
  rw [map_pow,show sample (delta A f z) z xVar = Polynomial.X from insert_X ..,map_sub,map_mul] at he
  exact (dvd_sub_left (dvd_mul_of_dvd_right hv _)).mp he

variable {A : I → Frame} {q : I → ℕ} {u k l : ℕ}
abbrev Grid (P : Panel) (q : I → ℕ) (b w S h m u l : ℕ) :=
  (plan q b w m u l).Grid P q S h
def rest (A : I → Frame) (P : Panel) (q : I → ℕ) (b w S h m u l : ℕ) (i : I) :
    Grid P q b w S h m u l →ₗ[L] Panel :=
  peel.comp ((A i).move.toLinearMap.comp ((plan q b w m u l).adjust P A q S h i))
theorem within (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hb : 4 ≤ b) (hw : 1 ≤ w)
    (i : I) (x : Grid P q b w S h m u l) :
    (plan q b w m u l).adjust P A q S h i x ∈ strip b w S :=
  Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier₄_room hu hv hb hw (x.2 i))
def column (A : I → Frame) (P : Panel) (q : I → ℕ) (b w S h m u l : ℕ) (i : I) :
    Grid P q b w S h m u l →ₗ[L] Panel ⧸ curtain (alt (q i) l) :=
  (trim (alt (q i) l)).comp (scale.toLinearMap.comp
      ((Fibre.lower (top ((A i).move P)) (line ((A i).move P)) (b-8)).comp
        (rest A P q b w S h m u l i)))
theorem room (he : degreeOf 3 P + 4 ≤ E) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : 8 ≤ b) (hw : 1 ≤ w) (i : I) (x : Grid P q b w S h m u l) :
    column A P q b w S h m u l i x ∈
        Fibre.space (b-8) w (S+8+(b-8)) E (alt (q i) l) := by
  have hz := ((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  rw [show S+8+(b-8) = S+b by omega]
  exact Fibre.scaled ((Apex.face_degree _ 4 0 0).trans hz)
    ((Apex.face_degree _ 2 1 1).trans hz)
    (peel_strip ((A i).move_strip (within (A:=A) hu hv (by omega) hw i x))) _

def check (A : I → Frame) (he : degreeOf 3 P + 4 ≤ E) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (hb : 8 ≤ b) (hw : 1 ≤ w) (q : I → ℕ) (S h m u l : ℕ) :
    Grid P q b w S h m u l →ₗ[L] Fibre.Data q (b-8) w (S+8) E l :=
  LinearMap.pi fun i =>
    (column A P q b w S h m u l i).codRestrict
      (Fibre.space (b-8) w (S+8+(b-8)) E (alt (q i) l))
      (room (A:=A) (q:=q) (S:=S) (h:=h) (m:=m) (u:=u) (l:=l) he hu hv hb hw i)

theorem coupled {M M' N N' D : Type} [AddCommGroup M] [Module L M]
    [Module.Finite L M] [AddCommGroup M'] [Module L M'] [Module.Finite L M']
    [AddCommGroup N] [Module L N] [Module.Finite L N]
    [AddCommGroup N'] [Module L N'] [Module.Finite L N']
    [AddCommGroup D] [Module L D] [Module.Finite L D]
    (T : (box b w S h) × M →ₗ[L] N) (U : (box b w S h) × M' →ₗ[L] N')
    (chk : (box b w S h) × M →ₗ[L] D) (hn : P ≠ 0)
    (htest : ∀ f : M, T (0,f) = 0 → f = 0)
    (hu : ∀ f : M', U (0,f) = 0 → f = 0)
    (hc : (S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L N + finrank L N' + finrank L D <
      S*layers b w h + finrank L M + finrank L M') :
    ∃ Q : box b w S h, ∃ f : M, ∃ g : M', T (Q,f) = 0 ∧ U (Q,g) = 0 ∧
      chk (Q,f) = 0 ∧ ¬P ∣ Q.val := by
  let fst := LinearMap.fst L (box b w S h) (M × M')
  let snd := LinearMap.snd L (box b w S h) (M × M')
  let V := (T.comp (fst.prod ((LinearMap.fst L _ _).comp snd))).prod
    ((U.comp (fst.prod ((LinearMap.snd L _ _).comp snd))).prod (chk.comp (fst.prod ((LinearMap.fst L _ _).comp snd))))
  have he (fg : M × M') (hz : V (0,fg) = 0) : fg = 0 :=
    Prod.ext (htest _ (congrArg Prod.fst hz))
      (hu _ (congrArg (fun t => t.2.1) hz))
  have hk : (S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L (N × N' × D) < S*layers b w h + finrank L (M × M') := by
    rw [finrank_prod,finrank_prod,finrank_prod]
    omega
  obtain ⟨Q,fg,hz,hnd⟩ := escape V hn he hk
  exact ⟨Q,fg.1,fg.2,congrArg Prod.fst hz,congrArg (fun t => t.2.1) hz,
    congrArg (fun t => t.2.2) hz,hnd⟩

def fee (q : I → ℕ) (b w S l E : ℕ) := Fibre.charge q (b-8) w (S+8) E l

variable {a : ℕ} {J : Switch}
theorem joined {p : Scheme} (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hb : Bounds p P u S h)
    {D : Type} [grp : AddCommGroup D] [vec : Module L D] [fin : Module.Finite L D]
    (chk : p.Grid P q S h →ₗ[L] D)
    (hc : fits P p q S h a u (finrank L D)) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S, ∃ g : cone (u-4) p.w (S-degreeOf 3 P) a,
      Scheme.gridMap hb.regular hj.le hv.le A q S h (Q,f) = 0 ∧
      Congruence.gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
        hb.top hb.height p.w S (Q,g) = 0 ∧ chk (Q,f) = 0 ∧ ¬P ∣ Q.val := by
  have hb' : p.B ≤ 448 := (Nat.le_add_right ..).trans hb.size
  exact coupled
    (M := p.Extra P q S) (M' := cone (u-4) p.w (S-degreeOf 3 P) a)
    (N := p.Report S) (N' := report J.F u (p.w+1) (S+p.B) 100000000)
    (D := D) (b := p.B) (w := p.w) (S := S) (h := h)
    (Scheme.gridMap hb.regular hj.le hv.le A q S h)
    (Congruence.gate hJ hb.regular.1 hb' hb.max hj.le hv.le hb.top hb.height p.w S)
    chk hi.ne_zero
    (Scheme.gate_test hh (hp := hb.regular) (hu := hj.le) (hv := hv.le))
    (fun _ he => Congruence.gate_test hi hv hb.min he)
    (rank_fit hJ hj hv hb.max hb.room hc)

theorem bind_grid (hJ : Layout J a)
    (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (hb : Bounds (plan q b w m u l) P k S h) (hl : 8 ≤ b)
    (hc : fits P (plan q b w m u l) q S h a k (fee q b w S l E)) :
    ∃ Q : box b w S h, ∃ f : (plan q b w m u l).Extra P q S,
      ∃ g : cone (k-4) w (S-degreeOf 3 P) a,
      Scheme.gridMap hb.regular hj.le hv.le A q S h (Q,f) = 0 ∧
      Congruence.gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
        hb.top hb.height w S (Q,g) = 0 ∧
      check (w:=w) A he hj.le hv.le hl hb.regular.2 q S h m u l (Q,f) = 0 ∧ ¬P ∣ Q.val := by
  have hb' : b ≤ 448 := (Nat.le_add_right ..).trans hb.size
  have hd := Fibre.total q (b-8) w (S+8) E l
  exact joined hJ hi hj hv hh hb
    (D := Fibre.Data q (b-8) w (S+8) E l) (grp := inferInstance) (vec := inferInstance) (fin := inferInstance)
    (check (w:=w) A he hj.le hv.le hl hb.regular.2 q S h m u l)
    (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)

def Covers (A : I → Frame) (P Q : Panel) (q : I → ℕ) (l : ℕ) : Prop :=
  ∀ (i : I), q i = 4 → ∀ {f : Polynomial L} {z : L}, sample f z P = 0 →
    ¬(A i).hit f z → (top ((A i).move P)).eval z ≠ 0 →
    (Polynomial.X - Polynomial.C (A i).α)^(alt (q i) l) ∣ sample f z Q

theorem train (hJ : Layout J a)
    (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (hb : Bounds (plan q b w m u l) P k S h) (hl : 8 ≤ b)
    (ht : w + 16 ≤ m) (hl' : l = 2)
    (hc : fits P (plan q b w m u l) q S h a k (fee q b w S l E)) :
    ∃ Q ∈ box b w S h, ¬P ∣ Q ∧ trained₄ A q (plan q b w m u l) P Q ∧
      residue J P Q b k ∧ Covers A P Q q l := by
  obtain ⟨Q,f,g,hf,hg,hc',hnd⟩ := bind_grid hJ hi hj hv he hh hb hl hc
  refine ⟨Q,Q.property,hnd,fun i => ?_,⟨g.val,Congruence.gate_zero hg⟩,?_⟩
  · have hz := Scheme.gate_zero hf i
    rw [Scheme.gate_value,trim_zero] at hz
    exact ⟨(A i).multiplier₄ P b w S ((plan q b w m u l).need i) (q i) (f i),hz⟩
  intro i hq f₀ z hz hm hd
  let R := (plan q b w m u l).adjust P A q S h i (Q,f)
  have he' : sample f₀ z R = sample f₀ z Q.val := by
    change sample f₀ z (Q.val-P*(A i).multiplier₄ P b w S ((plan q b w m u l).need i) (q i) (f i)) = _
    rw [map_sub,map_mul,hz,zero_mul,sub_zero]
  have hr : R ∈ strip b w S :=
    within (A:=A) (q:=q) (m:=m) (u:=u) (l:=l) (h:=h) hj.le hv.le hb.regular.1 hb.regular.2 i (Q,f)
  have hr' := (A i).move_strip hr
  have hw : degreeOf 1 ((A i).move R) ≤ w :=
    degreeOf_le_iff.mpr fun d hd => (mem_strip.mp hr' d hd).2.1
  have hP : jdeg (peel ((A i).move R)) ≤ b-8 :=
    jdeg_le.mpr fun d hd => (mem_strip.mp (peel_strip hr') d hd).1
  have hem : xVar^((plan q b w m u l).need i) ∣ (A i).shift R :=
    trim_zero.mp (Scheme.gate_zero hf i)
  rw [← he']
  apply peel_contact hP (ready hi hj.le hv ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))) hz hm hd
    hem hw (ht.trans (by simp [plan,need]; omega)) (by simp [alt,hq,hl'])
  have ht' : xVar^(alt (q i) l) ∣ scale (Fibre.lower (top ((A i).move P))
      (line ((A i).move P)) (b-8) (peel ((A i).move R))) :=
    trim_zero.mp (congrArg Subtype.val (congrFun hc' i))
  have hs := map_dvd (Fibre.stretch (top ((A i).move P))) ht'
  rw [map_pow,Fibre.stretch_x,Fibre.commutes,Fibre.restores hP] at hs
  exact hs

section
variable {f : Polynomial L} {z : L} {r : ℕ}
theorem order (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (he : sample f z P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ A q (plan q b w m u r) P Q)
    (hg : Covers A P Q q r) (i : I) :
    (Polynomial.X - Polynomial.C (A i).α)^(weight P A q f z m u r i) ∣ sample f z Q := by
  by_cases hm : (A i).hit f z
  · obtain ⟨M,hM⟩ := ht i
    have hx := (A i).contact_at hm hM
    rw [map_sub,map_mul,he,zero_mul,sub_zero] at hx
    rw [weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
      fun h => h.2.1 hm)]
    exact hx
  · by_cases h₄ : q i = 4
    · by_cases hd : (top ((A i).move P)).eval z = 0
      · rw [weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
          zero_add,pow_zero]
        exact one_dvd _
      · rw [weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
          fun h => hd h.2.2),zero_add]
        exact hg i h₄ he hm hd
    · simp [weight,hm,alt,h₄]

end
section
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {w : K}
variable {f : Decoders} {z : K} {v μ ν : ℕ}
theorem fixed (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hex : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
    (hr : residue (bank B V F w) P Q b k)
    (hg : Covers (frame r B V F w) P Q q l)
    (hl : lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hx : Pressure.ht Q < depth q m u l k a μ ν) : sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hj hq he
  rw [bank_value hh] at hd
  have hy := floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
    _ (order hi hj.le hv hex he hq ht hg)
  rw [lift_degree,hh.height z hz] at hy
  exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end
end Miss.Overlap
end Pressure
end Quartz72
end
