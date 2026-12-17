import ProximityPrize.SubmissionLower.AxisSingle89
import ProximityPrize.SubmissionLower.Band78_OrdCoreS2

section MergedAxisFactor89

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1_14 K1_14_3 Polynomial Finset
open Research6969
open Pade.Native (Sep sheets parent_witness sheets_iff stable)
open PadeNativeQuotient (Native)
open scoped Polynomial Classical
@[instance_reducible] private def seedGCD89 : NormalizedGCDMonoid Seeds := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (σ := Fin 2)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Seeds)
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds

def Triple98 (f : Equation) : Prop :=
  ∃ H R Rz : Equation, f=H*(R*Rz) ∧ H.natDegree ≤ 30 ∧ R.natDegree ≤ 30 ∧ Rz.natDegree ≤ 30

def Large98 (f : Equation) : Prop :=
  ∃ H R : Equation, f=H*R ∧ R.natDegree ≤ 30 ∧ 31 ≤ H.natDegree ∧ Irreducible H

theorem split89 (n : ℕ) {f : Equation} (pr : f.IsPrimitive)
    (lo : 31 ≤ f.natDegree) (hi : f.natDegree ≤ 61) (le : f.natDegree ≤ n) :
    Triple98 f ∨ Large98 f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases irr : Irreducible f
    · exact Or.inr ⟨f,1,(mul_one _).symm,by simp,lo,irr⟩
    have nu : ¬IsUnit f := by
      intro u
      have := natDegree_eq_zero_of_isUnit u
      omega
    obtain ⟨a,b,eq,na,nb⟩ : ∃ a b : Equation, f = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra! h
      exact irr ⟨nu, fun a b he => or_iff_not_imp_left.mpr (h a b he)⟩
    have takeBig (a b : Equation) (eq : f=a*b) (nb : ¬ IsUnit b) (big : 31 ≤ a.natDegree) :
        Triple98 f ∨ Large98 f := by
      have ap := isPrimitive_of_dvd pr (show a∣f from ⟨b,eq⟩)
      have bp := isPrimitive_of_dvd pr (show b∣f from ⟨a,eq.trans (mul_comm ..)⟩)
      have pos : b.natDegree ≠ 0 := fun h => nb (JointOwnership.zero_grade_unit bp h)
      have deg := congrArg natDegree eq
      rw [natDegree_mul ap.ne_zero bp.ne_zero] at deg
      rcases ih ap big (by omega) (by omega) with ⟨H,R,Rz,cut,hh,rr,zz⟩ | ⟨H,R,cut,_,hg,ir⟩
      · left
        have nz := (cut ▸ ap.ne_zero : H*(R*Rz) ≠ 0)
        have hn := left_ne_zero_of_mul nz
        have qn := right_ne_zero_of_mul nz
        have rn := left_ne_zero_of_mul qn
        have zn := right_ne_zero_of_mul qn
        have ds := congrArg natDegree cut
        rw [natDegree_mul hn qn,natDegree_mul rn zn] at ds
        by_cases merge : H.natDegree+R.natDegree ≤ 30
        · exact ⟨H*R,Rz,b,by rw [eq,cut]; ac_rfl,natDegree_mul_le.trans merge,zz,by omega⟩
        exact ⟨H,R,Rz*b,by rw [eq,cut]; ac_rfl,hh,rr,natDegree_mul_le.trans (by omega)⟩
      · right
        have nz := (cut ▸ ap.ne_zero : H*R ≠ 0)
        have ds := congrArg natDegree cut
        rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at ds
        exact ⟨H,R*b,by rw [eq,cut,mul_assoc],natDegree_mul_le.trans (by omega),hg,ir⟩
    by_cases ca : 31 ≤ a.natDegree
    · exact takeBig a b eq nb ca
    by_cases cb : 31 ≤ b.natDegree
    · exact takeBig b a (eq.trans (mul_comm ..)) na cb
    exact Or.inl ⟨a,b,1,by simpa using eq,by omega,by omega,by simp⟩

theorem projected_factor89 {parents : Finset Surface} (geo : ∀ q ∈ parents, Parent q)
    {f H B : Equation} (pr : ProjectedProduct parents f) (eq : f=H*B)
    (ir : Irreducible H) (de : 31 ≤ H.natDegree) :
    ∃ q ∈ parents, ProjectedProduct {q} H ∧ Irreducible (H.map (algebraMap Seeds SeedField)) := by
  have hp := isPrimitive_of_dvd pr.primitive (show H∣f from ⟨B,eq⟩)
  have bp := isPrimitive_of_dvd pr.primitive (show B∣f from ⟨H,eq.trans (mul_comm ..)⟩)
  have dk := congrArg natDegree eq
  rw [natDegree_mul hp.ne_zero bp.ne_zero] at dk
  obtain ⟨q,hq,out⟩ : ∃ q ∈ parents, C B ∉ q.asIdeal := by
    by_contra! h
    have := natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member pr h) bp.ne_zero
    omega
  have hit := pr.vanishes q hq
  rw [eq,map_mul] at hit
  have own := (q.isPrime.mem_or_mem hit).resolve_right out
  obtain ⟨A,ap,ai,_⟩ := irreducible_sheet89 (geo q hq)
  have div : A ∣ H := NativeOrdinateMass.divides_of_member ap
    (by intro r hr;rw [mem_singleton] at hr;subst r;exact own)
  have asso := ai.associated_of_dvd ir div
  have se : (H.map (algebraMap Seeds SeedField)).Separable := by
    apply pr.separable.of_dvd
    rw [eq,Polynomial.map_mul]
    exact dvd_mul_right .. 
  let := seedGCD89
  refine ⟨q,hq,⟨by omega,hp,se,?_,?_⟩,
    (hp.irreducible_iff_irreducible_map_fraction_map (K:=SeedField)).mp ir⟩
  · intro r hr
    rw [mem_singleton] at hr;subst r;exact own
  · intro Q k nz roots
    exact asso.pow_pow.dvd'.trans (ap.divides_leading Q k nz roots)

theorem lift_root89 {q : Surface} (geo : Parent q) {H : Equation}
    (pr : ProjectedProduct {q} H) (ir : Irreducible (H.map (algebraMap Seeds SeedField)))
    {z : Sep} (zero : aeval z (H.map (algebraMap Seeds SeedField)) = 0) :
    ∃ t : Sep, OnSeedFibre q (z:SeedClosure) (t:SeedClosure) := by
  obtain ⟨y,v,sh,hit⟩ := parent_witness (parents:={q}) (mem_singleton_self _) geo
  have asso := assoc_hit89 pr ir hit
  have he : minpoly SeedField (y:SeedClosure) = minpoly SeedField y :=
    minpoly.algHom_eq (IntermediateField.val (separableClosure SeedField SeedClosure))
      (fun _ _ h => Subtype.ext h) y
  rw [he] at asso
  have hz : aeval z (minpoly SeedField y) = 0 := by
    obtain ⟨p,hp⟩:=asso.dvd
    rw [hp,map_mul,zero,zero_mul]
  have conj := (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral (R:=SeedField) y)).mpr hz
  obtain ⟨σ,actual⟩:=conj.symm.exists_algEquiv
  have ss : sheets {q} z (σ v) := actual ▸ stable {q} σ sh
  obtain ⟨r,rr,hr⟩ := (sheets_iff ..).mp ss
  rw [mem_singleton] at rr
  subst r
  exact ⟨σ v,hr⟩

private theorem on_eq89 {r : Surface} {y v : Sep}
    (hit : OnSeedFibre r (y:SeedClosure) (v:SeedClosure)) (D : Equation)
    (ok : C D ∈ r.asIdeal) : aeval y (D.map (algebraMap Seeds SeedField)) = 0 := by
  let emb := (separableClosure SeedField SeedClosure).val
  apply emb.injective
  change emb (aeval y (D.map (algebraMap Seeds SeedField))) = emb 0
  rw [map_zero,← aeval_algHom_apply emb y]
  rw [← hit,RingHom.mem_ker] at ok
  change (eval₂RingHom (eval₂RingHom seedGeneric (y:SeedClosure)) (v:SeedClosure)) (C D) = 0 at ok
  rw [coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom] at ok
  rw [aeval_def,eval₂_map]
  exact ok

theorem control_pair89 {q : Surface} (geo : Parent q) {H R f : Equation}
    (pr : ProjectedProduct {q} H) (ir : Irreducible (H.map (algebraMap Seeds SeedField)))
    {parents : Finset Surface} (full : ProjectedProduct parents f) (eq : f=H*R)
    {G : Pade.Row SeedField} (N : Native G) (owner : N.poly ∈ q.asIdeal)
    (same : ∀ r ∈ parents, ∀ y v w : SeedClosure, OnSeedFibre q y v → OnSeedFibre r y w → v=w) :
    Pade.Controls (G.map (algebraMap SeedField Sep)) (sheets parents) (R.natDegree + G.graphDegree) := by
  intro s d hd
  rw [Pade.Row.degree_map]
  refine Nat.add_le_add_right ?_ _
  let R' := R.map (algebraMap Seeds SeedField)
  have rn := right_ne_zero_of_mul (eq ▸ full.primitive.ne_zero : H*R ≠ 0)
  have rn' : R' ≠ 0 := (map_ne_zero_iff (mapRingHom _) (map_injective _ (IsFractionRing.injective Seeds SeedField))).mpr rn
  have sub : s ⊆ (R'.aroots Sep).toFinset := by
    intro x hx
    obtain ⟨sh,miss⟩ := hd x hx
    obtain ⟨r,hr,tr⟩ := (sheets_iff ..).mp sh
    have root := on_eq89 tr _ (full.vanishes r hr)
    rw [eq,Polynomial.map_mul,map_mul] at root
    apply Multiset.mem_toFinset.mpr
    refine mem_aroots.mpr ⟨rn', (mul_eq_zero.mp root).resolve_left ?_⟩
    intro zh
    obtain ⟨t,th⟩ := lift_root89 geo pr ir zh
    have tv := same r hr _ _ _ th tr
    have onset := (NativeGraphMarks.owner_iff N th).mp owner
    apply miss
    apply sub_eq_zero.mpr
    let emb := (separableClosure SeedField SeedClosure).val
    apply emb.injective
    simp only [Pade.Row.map,map_mul,Polynomial.eval_map]
    change emb (aeval x G.a)*emb (d x) = emb (aeval x G.b)
    rw [← aeval_algHom_apply,← aeval_algHom_apply]
    rw [tv] at onset
    simp only [Pade.Row.map,Polynomial.eval_map] at onset
    exact onset
  refine (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (natDegree_map_le.trans (natDegree_map_le (p:=R)))

end
end Research6966.AxisWitness89

end MergedAxisFactor89

section MergedAxisCost89
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Research6969 Lower6960
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.ShaveS2Core
open Koala6978.Band78.PacketS2 (Packet)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open scoped Polynomial Classical

def dual89 (b : Book) (w t : ℕ) : Prop :=
  b.seedCredit = 1490000000000 ∧ b.ordinateCredit = 5000000000000 ∧
  121*b.seedMass < p ∧ w ≤ 12250 ∧
  b.fee + 33302*b.seedMass + 15568435702598*w + 1174019244583*(min w 1369) + 12000 ≤ t + 155000000000000 ∧
  b.fee + 33302*b.seedMass + 69466785631766*(min w 1369) + 12000 ≤
    t + 155000000000000

instance (b : Book) (w t : ℕ) : Decidable (dual89 b w t) := by
  unfold dual89; infer_instance

private theorem fixed89 {e n : ℕ} (le : e ≤ n) (hi : n ≤ 61) (a b : ℕ) :
    priceS2 e a b ≤ coeffP n * (a + p * b) + 4000 := by
  unfold priceS2 priceS2Axis
  split
  · omega
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (coeffP_mono le))
  exact (Nat.mul_le_mul (show max 3 e-1 ≤ 60 by omega) (by omega : e≤61)).trans (by decide)


private theorem mix93 (h r : ℕ) (lo : 31 ≤ h) (hi : h + r ≤ 61) :
    11 * coeffP h + 34 * coeffP r ≤ 11 * 33302 := by
  have t := Nat.add_le_add_right
    (Nat.mul_le_mul_left 11 (coeffP_mono (show h ≤ 61 - r by omega))) (34 * coeffP r)
  apply t.trans
  have cap : r ≤ 30 := by omega
  interval_cases r <;> decide

private theorem slopes93 (a b u v : ℕ)
    (bound : 11*a + 34*b ≤ 11*33302) (small : b ≤ 8006) :
    a*u + b*v ≤ 33302*u ∨ a*u + b*v ≤ 8006*(u+v) + 551*u := by
  have t := Nat.mul_le_mul_right u bound
  simp only [Nat.add_mul, Nat.mul_assoc] at t
  by_cases cut : 11*v ≤ 34*u
  · have g := Nat.mul_le_mul_left b cut
    rw [mul_left_comm b 11,mul_left_comm b 34] at g
    left;omega
  · have g := Nat.mul_le_mul_right (11*v-34*u) small
    rw [Nat.mul_sub, mul_left_comm b 11,mul_left_comm b 34] at g
    right;omega

private theorem sep93 (h x u:ℕ) (hi : h ≤ 61) :
    priceS2 h x u ≤ 33302*x + 2130706433*(coeffP h*u) + 4000 := by
  apply (fixed89 le_rfl hi x u).trans
  have e := Nat.mul_le_mul_right x (coeffP_mono hi)
  change coeffP h * x ≤ 33302*x at e
  change coeffP h * (x+2130706433*u) + 4000 ≤ _
  rw [Nat.mul_add,mul_left_comm (coeffP h) 2130706433]
  omega

private theorem bill89 {b : Book} {w t : ℕ} (d : dual89 b w t)
    {paid h r x y u v : ℕ}
    (bill : paid + b.ordinateCredit*(h+r) + b.seedCredit*(x+y) ≤ b.fee)
    (sm : x+y ≤ b.seedMass) (lim : u+v ≤ w) (hw : u ≤ x) (rw' : v ≤ y)
    (lo : 31 ≤ h+r) (hi : h+r ≤ 61) (rm : r ≤ 30)
    (cash : h ≤ 30 ∨ u < 1370) :
    paid + priceS2 h x u + priceS2 r y v ≤ t := by
  obtain ⟨ds,do',_,capW,pa,pb⟩ := d
  rw [ds,do'] at bill
  by_cases small : h ≤ 30
  · have a := fixed89 small (by decide) x u
    have c := fixed89 rm (by decide) y v
    change priceS2 h x u ≤ 8006 * (x + 2130706433 * u) + 4000 at a
    change priceS2 r y v ≤ 8006 * (y + 2130706433 * v) + 4000 at c
    omega
  have m : u ≤ min w 1369 := by omega
  have a := sep93 h x u (by omega)
  have c := sep93 r y v (by omega)
  rcases slopes93 _ _ u v (mix93 h r (by omega) hi) (coeffP_mono rm) with z|z <;> omega

theorem price_pair89 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 31 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 61)
    {H R : Equation} (eq : P.projected=H*R) (rm : R.natDegree ≤ 30)
    (cash : H.natDegree ≤ 30 ∨ axisDegree H 1 < 1370) :
    Γ.card ≤ t := by
  have hp := isPrimitive_of_dvd pr.primitive (show H∣P.projected from ⟨R,eq⟩)
  have rp := isPrimitive_of_dvd pr.primitive (show R∣P.projected from ⟨H,eq.trans (mul_comm ..)⟩)
  have cov := P.bill
  have sc := P.seed_cap
  have cap := P.axis_cap 1
  rw [eq,natDegree_mul hp.ne_zero rp.ne_zero] at lo hi cov
  rw [eq,K1_14_4.seedDegree_mul hp.ne_zero rp.ne_zero] at sc
  rw [K1_14_4.seedDegree_mul hp.ne_zero rp.ne_zero] at cov
  rw [eq,KoalaRect.axisDegree_mul hp.ne_zero rp.ne_zero] at cap
  have due := bill89 d cov sc cap (axisDegree_le_seedDegree H 1) (axisDegree_le_seedDegree R 1) lo hi rm cash
  let rem := Γ \ P.paid
  let ev (z : K) (A : Equation) := (A.map (graphEval (M.label z))).eval (atX (F.scalar z))
  have root (z : K) (hz : z ∈ rem) : ev z H = 0 ∨ ev z R = 0 := by
    obtain ⟨q,hq,hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
    have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
    have ez : ev z P.projected = 0 := by
      simpa [ev,K1_14.jetAt,Polynomial.eval₂_C,Polynomial.eval_map] using h0
    rw [eq] at ez
    unfold ev at ez
    rw [Polynomial.map_mul,eval_mul,mul_eq_zero] at ez
    exact ez
  have se := pr.separable
  rw [eq,Polynomial.map_mul] at se
  have ct (e a : ℕ) (ed : e ≤ 61) (ad : a ≤ b.seedMass) :
      (2*e-1)*a < p :=
    (Nat.mul_le_mul (by omega : 2*e-1 ≤ 121) ad).trans_lt d.2.2.1
  let S := rem.filter fun z => ev z H = 0
  let T := rem.filter fun z => ¬ ev z H = 0
  have hcnt := owned_count_s2_6978 F
    (show S ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH H hp
    (se.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have rcnt := owned_count_s2_6978 F
    (show T ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH R rp
    (se.of_dvd (dvd_mul_left ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega))
    (fun z hz => (root z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
  have both : S.card + T.card = rem.card := rem.card_filter_add_card_filter_not _
  have sub : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  omega

theorem tiny_triple98 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 31 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 61)
    (tiny : Triple98 P.projected) : Γ.card ≤ t := by
  obtain ⟨H,R,Rz,eq,hh,rr,zz⟩ := tiny
  have hp := isPrimitive_of_dvd pr.primitive (show H∣P.projected from ⟨R*Rz,eq⟩)
  have qp := isPrimitive_of_dvd pr.primitive (show R*Rz∣P.projected from ⟨H,eq.trans (mul_comm ..)⟩)
  have rp := isPrimitive_of_dvd qp (dvd_mul_right ..)
  have zp := isPrimitive_of_dvd qp (dvd_mul_left ..)
  have cov := P.bill
  have sc := P.seed_cap
  have cap := P.axis_cap 1
  rw [eq,natDegree_mul hp.ne_zero qp.ne_zero,natDegree_mul rp.ne_zero zp.ne_zero] at lo hi cov
  rw [eq,K1_14_4.seedDegree_mul hp.ne_zero qp.ne_zero,K1_14_4.seedDegree_mul rp.ne_zero zp.ne_zero] at sc
  rw [K1_14_4.seedDegree_mul hp.ne_zero qp.ne_zero,K1_14_4.seedDegree_mul rp.ne_zero zp.ne_zero] at cov
  rw [eq,KoalaRect.axisDegree_mul hp.ne_zero qp.ne_zero,KoalaRect.axisDegree_mul rp.ne_zero zp.ne_zero] at cap
  let rem := Γ \ P.paid
  let ev (z : K) (A : Equation) := (A.map (graphEval (M.label z))).eval (atX (F.scalar z))
  have root (z : K) (hz : z ∈ rem) : ev z H = 0 ∨ ev z R = 0 ∨ ev z Rz = 0 := by
    obtain ⟨q,hq,hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
    have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
    have ez : ev z P.projected = 0 := by
      simpa [ev,K1_14.jetAt,Polynomial.eval₂_C,Polynomial.eval_map] using h0
    rw [eq] at ez
    unfold ev at ez
    simp only [Polynomial.map_mul,eval_mul,mul_eq_zero] at ez
    exact ez
  have se := pr.separable
  rw [eq,Polynomial.map_mul,Polynomial.map_mul] at se
  have ct (e a : ℕ) (ed : e ≤ 61) (ad : a ≤ b.seedMass) :
      (2*e-1)*a < p :=
    (Nat.mul_le_mul (by omega : 2*e-1 ≤ 121) ad).trans_lt d.2.2.1
  let S := rem.filter fun z => ev z H = 0
  let T := rem.filter fun z => ev z R = 0
  let V := rem.filter fun z => ev z Rz = 0
  have sq := se.of_dvd (dvd_mul_left ..)
  have subset : rem ⊆ S ∪ (T ∪ V) := by
    intro z hz
    simp only [mem_union,S,T,V,mem_filter,hz,true_and]
    exact root z hz
  have total : rem.card ≤ S.card+(T.card+V.card) :=
    (card_le_card subset).trans ((card_union_le S _).trans (Nat.add_le_add_left (card_union_le T V) _))
  have sub : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  have cnt0 := owned_count_s2_6978 F
    (show S ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH H hp
    (se.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost0 := cnt0.trans (fixed89 hh (by decide) _ _)
  change S.card ≤ 8006 * (K1_14_4.seedDegree H + 2130706433 * axisDegree H 1) + 4000 at cost0
  have bd0 := axisDegree_le_seedDegree H 1
  have cnt1 := owned_count_s2_6978 F
    (show T ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH R rp
    (sq.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost1 := cnt1.trans (fixed89 rr (by decide) _ _)
  change T.card ≤ 8006 * (K1_14_4.seedDegree R + 2130706433 * axisDegree R 1) + 4000 at cost1
  have bd1 := axisDegree_le_seedDegree R 1
  have cnt2 := owned_count_s2_6978 F
    (show V ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH Rz zp
    (sq.of_dvd (dvd_mul_left ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost2 := cnt2.trans (fixed89 zz (by decide) _ _)
  change V.card ≤ 8006 * (K1_14_4.seedDegree Rz + 2130706433 * axisDegree Rz 1) + 4000 at cost2
  have bd2 := axisDegree_le_seedDegree Rz 1
  obtain ⟨ds,do',_,_,pa,_⟩ := d
  generalize he : P.paid.card = spent at cov sub
  rw [ds,do'] at cov
  omega

end
end Research6966.AxisWitness89


end MergedAxisCost89
