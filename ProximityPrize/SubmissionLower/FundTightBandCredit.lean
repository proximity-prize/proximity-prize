import ProximityPrize.SubmissionLower.Debit
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.TightBandCredit
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}


theorem rise_tight (hh : h≤1007) (H : Form k) :
    altitude 132078 H ≤ altitude (131071+h) H + (1007-h)*H.totalDegree := by
  apply altitude_iff.mpr
  intro x hx
  have hb := Raw.ceiling (131071+h) H x hx
  have ht : x.sum (fun _ v => v) ≤ H.totalDegree :=
    Finset.le_sup (f:=fun y : Shape => y.sum fun _ v => v) hx
  change Finsupp.degree x ≤ H.totalDegree at ht
  have hd : (131071+h)*Finsupp.degree x + (1007-h)*Finsupp.degree x =
      132078*Finsupp.degree x := by
    rw [←Nat.add_mul,show 131071+h+(1007-h)=132078 by omega]
  nlinarith only [hb,hd,Nat.mul_le_mul_left (1007-h) ht]

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ δ₀ x : ℕ) (o : Tiers),
    0<r ∧ M≤190 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ o.test b u a w l e x (w/3) (2*w/3)=true ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    Good b u a w l m e δ₀ o.cap L h ∧
    0<p ∧ 262144*δ+q*(132078*degBox A U) ≤
          p*(262144*δ₀)+q*((M*178324-r*(L+(1007-h)*b))*sizeBox A U)

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤256 ∧ U+u≤111
  tall : Below b u (256+b) (111+u) n
  care : ∀ L h, h≤1007 → (131071+h)*b≤L → L≤(b+u)*178324 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132078) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178324 ≤ altitude 132078 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132078 := by have := τ.wide; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩ :=
    (s.care L₀ _ τ.wide (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132078 (M*178324-r*altitude 132078 H) := by
    by_contra! hle
    have hcol := (linear_lower A U 132078 (M*178324-r*altitude 132078 H)).trans
      (Nat.add_le_add_right hle _)
    have hshift := Nat.sub_le_sub_left (Nat.mul_le_mul_left r (rise_tight τ.wide H)) (M*178324)
    have hv := Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (sizeBox A U) hshift).trans hcol)
    rw [mul_add q] at hv
    have hb : ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i) ≤
        262144*δ₀ := by
      apply Nat.le_of_mul_le_mul_left _ hp
      unfold v at hv
      change q*((M*178324-r*(L₀+(1007-D.natDegree)*H.totalDegree))*sizeBox A U) ≤ q*(∑ i,shortCost A U (M-r*μ i))+q*(132078*degBox A U) at hv
      omega
    obtain ⟨g⟩ := src.table
    have hz := hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
    exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
      hb hbound hgood)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132078 (H^j*F) = j*altitude 132078 H + altitude 132078 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132078 (H^r*F) < M*178324 := by
    rw [hx]
    omega
  have hk : altitude 132078 (H*F) < M*178324 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132078 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46246) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Bridge where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  left : ℕ
  price : ℕ
  tiers : Tiers

theorem Good.linearAffine {slope k₀ i' h' k' : ℕ} (hp : 0<p+q)
    (hj : OnLine p q i j k₀) (hh : OnLine p q i' h' k')
    (hi : Biv.allowed (131071+i') i m e) (hd : Biv.allowed (131071+h') j m e)
    (hk : Biv.allowed (131071+k') k₀ m e)
    (hsi : i' * b ≤ i) (hsj : h' * b ≤ j) (hsk : k' * b ≤ k₀)
    (h₀ : Good b u a w l m e (δ + slope * (i - i' * b)) c i i')
    (h₁ : Good b u a w l m e (δ + slope * (k₀ - k' * b)) c k₀ k') :
    Good b u a w l m e (δ + slope * (j - h' * b)) c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hh' : OnLine p q (i' * b) (h' * b) (k' * b) := by
    simpa only [Nat.mul_comm b] using hh.scale b
  have hδ : OnLine p q (δ + slope * (i - i' * b)) (δ + slope * (j - h' * b))
      (δ + slope * (k₀ - k' * b)) :=
    (OnLine.fixed p q δ).add ((hj.sub hh' hsi hsj hsk).scale slope)
  have hr := ((((((ht.right (sizeBox (a-b) (w-u))).add
    (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
    (hδ.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleBox a w))
  have hs := (((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
    (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
    (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
  exact hr.below.strict hs hp h₀ h₁

theorem Good.trapezoidAffine {slope : ℕ} (hs : Biv.allowed 131071 j m e)
    (hi : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : Good b u a w l m e (δ + slope * i) c i 0)
    (h₁ : Good b u a w l m e (δ + slope * (max i (132078*b)-1007*b)) c (max i (132078*b)) 1007)
    (h₂ : Good b u a w l m e (δ + slope * j) c j 0)
    (h₃ : Good b u a w l m e (δ + slope * (j-1007*b)) c j 1007)
    (hh : h≤1007) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Good b u a w l m e (δ + slope * (L-h*b)) c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := max_le hl hd
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hdMid : h*b ≤ max i ((131071+h)*b) :=
    (Nat.mul_le_mul_right b (show h≤131071+h by omega)).trans (le_max_right ..)
  have hdTop : 1007*b≤ max i (132078*b) :=
    (Nat.mul_le_mul_right b (by decide : 1007≤132078)).trans (le_max_right ..)
  have hA := Good.linearAffine hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx (allowed_down hs hj le_rfl)
    (by simp) hdMid hdTop
    (by simpa only [Nat.zero_mul,Nat.sub_zero] using h₀) h₁
  have hB := Good.linearAffine hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy (allowed_down hs le_rfl le_rfl)
    (by simp) ((hdMid.trans hh₀).trans hr) (hdTop.trans hj)
    (by simpa only [Nat.zero_mul,Nat.sub_zero] using h₂) h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Good.linearAffine hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy
    hdMid (hdMid.trans hh₀) ((hdMid.trans hh₀).trans hr) hA hB

def Bridge.test (b u n A U i : ℕ) (y : Bridge) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩ := y
  let slope := (q*r*massFast A U + 262144*p - 1) / (262144*p)
  decide (0<r ∧ M≤190 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324 ∧
    Allows b u 0 0 n x ∧ 0<p ∧
    262144*δ+q*(132078*degFast A U)+q*r*(1007*b)*massFast A U ≤
      p*(262144*δ₀)+q*(M*178324*massFast A U)) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    corner b u a w l m e (δ₀ + slope * i) o.cap i 0 &&
    corner b u a w l m e (δ₀ + slope * (max i (132078*b)-1007*b)) o.cap (max i (132078*b)) 1007 &&
    corner b u a w l m e (δ₀ + slope * j) o.cap j 0 &&
    corner b u a w l m e (δ₀ + slope * (j-1007*b)) o.cap j 1007 &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Bridge.sound {y : Bridge} (hy : y.test b u n A U i=true) (hh : h≤1007)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
  let slope := (q*r*massFast A U + 262144*p - 1) / (262144*p)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hy
  change L≤j at hr
  have had : Biv.allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,δ₀ + slope * (L-h*b),x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
    allowed_down had hr hh,hb,Good.trapezoidAffine had hi hj (corner_sound hw hu h₀)
    (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hh hl hr hd,hp,?_⟩
  have hdiv : q*r*massFast A U ≤ p*(262144*slope) := by
    have hm' : 0 < 262144*p := by omega
    have h1 : 262144*p*slope + (q*r*massFast A U + 262144*p - 1) % (262144*p) =
        q*r*massFast A U + 262144*p - 1 := Nat.div_add_mod ..
    have h2 := Nat.mod_lt (q*r*massFast A U + 262144*p - 1) hm'
    have h3 : 262144*p*slope = p*(262144*slope) := by ring
    omega
  have hd' : h*b≤L :=
    (Nat.mul_le_mul_right b (show h≤131071+h by omega)).trans hd
  have he : L+(1007-h)*b = (L-h*b)+1007*b := by
    have hh' := Nat.mul_le_mul_right b hh
    rw [Nat.sub_mul]
    omega
  have hL : q*r*massFast A U * (L-h*b) ≤ p*(262144*(slope*(L-h*b))) := by
    have hmul := Nat.mul_le_mul_right (L-h*b) hdiv
    have h1 : p*(262144*slope)*(L-h*b) = p*(262144*(slope*(L-h*b))) := by ring
    omega
  have hsub : M*178324 ≤ (M*178324 - r*(L+(1007-h)*b)) + r*(L+(1007-h)*b) := by omega
  have hqsub := Nat.mul_le_mul_left q (Nat.mul_le_mul_right (massFast A U) hsub)
  have heq1 : p*(262144*(δ₀ + slope*(L-h*b))) = p*(262144*δ₀) + p*(262144*(slope*(L-h*b))) := by ring
  have heq2 : q*(((M*178324 - r*(L+(1007-h)*b)) + r*(L+(1007-h)*b))*massFast A U) =
      q*((M*178324 - r*(L+(1007-h)*b))*massFast A U) +
        q*r*massFast A U * (L-h*b) + q*r*(1007*b)*massFast A U := by rw [he]; ring
  rw [deg_fast hU,mass_fast hU]
  omega

def bridges (b u n A U j : ℕ) : ℕ → List Bridge → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound {ys : List Bridge} (hy : bridges b u n A U j i ys=true) (hh : h≤1007)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [bridges,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [bridges,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1007 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandOf (ys : List Bridge) (hy : bridges b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => bridges.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤256 ∧ U+u≤111) ∧ Tests.Below b u (256+b) (111+u) n ∧ (b+u)*178324<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

theorem JointSeed.supply (s : JointSeed b u n A U) : Tests.SeedSupply b u n A U := by
  intro k _ _ E _ _ _ _ _ fam ρ H R D S hb hu src fit τ rich
  subst b
  subst u
  exact s.seed src rich fit τ

end Aster71.Contact.TightBandCredit
