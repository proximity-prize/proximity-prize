import ProximityPrize.SubmissionLower.AxisWitness89

/- The narrow middle window reuses the q280 dimensional certificates from
   gunjoh001 8991a39f, Apache-2.0, at agreement 179526. The row operations
   are shared with the donor and the physical supply is replayed at both
   endpoints for the flat and large-degree carriers. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Research6966.AxisNarrow91
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow rectPower rectEvaluated rectDebit)
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open AxisWitness89 (Rows grade_bound col_bound reduced proj proj_zero proj_width proj_rank
  quotient_map done_zero finite_rank_or_zero boost scale_out cut_ground compressed two_slope)
open scoped Classical

variable {q : Surface} {H F : Equation} {P Q : Jet}

section
def envelope : Shape := ⟨2978,4145,900,504000⟩
def plan : Shape := ⟨2953,4104,900,491000⟩
def highPlan : Shape := ⟨2978,4145,900,491000⟩
def box (y : ℕ) : Fin 2 → ℕ := ![435000,y]
def area (y : ℕ) : ℕ := 435001 * (y+1)
def budget : ℕ := 912100000
def shortY (d : ℕ) := (50119/d+1)*d-1
def priceY (d : ℕ) := (shortY d + 1)*budget/4146
def bill (d e k i:ℕ) : ℕ :=
  if i<k then (shortY d+1)+d*900-2*d*i-e*(k-i)
  else if i=k then ((shortY d+1)-d*i)*(901-i) else 0
def high (d e k:ℕ) : ℕ := ∑ i ∈ range ((shortY d) / d+1), bill d e k i
def tailBill (d e k t:ℕ) : ℕ :=
  ∑ i ∈ Ico t ((shortY d) / d+1), bill d e k i
def low (k:ℕ) : ℕ :=
  let t:=k-51
  ∑ i ∈ range (901-t), (4105-7*t-i)
def twin (k:ℕ) : ℕ :=
  ∑ i ∈ range 901, if k ≤ i / 2 + 19 then 4105 else 0

def e0 (d:ℕ) : ℕ := cond (Nat.ble (2*d) 2510) 2510 (2*d)
def sqTop (d e l:ℕ) : ℕ :=
   let b:=(shortY d+1)+900*d
   (l+1)*(3*b*b+2*d*d*l*(2*l+1))+e*(6*(shortY d+1)*901*l+d*l*(l+1)*(2*l+1))
def sqPaid (d e l:ℕ) : ℕ :=
   let b:=(shortY d+1)+900*d
   (l+1)*(6*d*b*l)+e*(3*((shortY d+1)+901*d)*l*(l+1))

private def discountAt (d e i : ℕ) : ℕ :=
  3 * e * ((shortY d + 1) + 900 * d - 2 * d * i - e)

private def discount (d e l : ℕ) : ℕ := (l + 1) * discountAt d e l

def safeQ (d:ℕ) : Bool :=
  let e:=e0 d
  let l:=(shortY d)/d
  Nat.ble 50119 (shortY d) && Nat.ble (shortY d) 56000 &&
    Nat.ble (sqTop d e l) (sqPaid d e l + 6*e*(priceY d) + discount d e l)
def safeAll : ℕ → Bool
 | 0 => safeQ 90
 | n+1 => cond (safeQ (91+n)) (safeAll n) false

theorem tested (d:ℕ) (lo:90≤d) (hi:d≤6000) :
    (50119 ≤ shortY d ∧ shortY d ≤ 56000) ∧ sqTop d (e0 d) ((shortY d) / d) ≤
      sqPaid d (e0 d) ((shortY d) / d) + 6*(e0 d)*(priceY d) + discount d (e0 d) ((shortY d) / d) := by
  have aux (n:ℕ) (ok:safeAll n=true) (cap:d≤90+n) : safeQ d=true := by
    induction n with
    | zero => rw [show d=90 by omega];exact ok
    | succ n ih =>
      rw [safeAll] at ok
      cases h:safeQ (91+n) <;> simp [h] at ok
      by_cases last:d=91+n
      · rw [last];assumption
      exact ih ok (by omega)
  have yes : safeAll 5910 = true := by decide +kernel
  simpa only [safeQ,Bool.and_eq_true,Nat.ble_eq] using aux 5910 yes (by omega)

def term (d e i:ℕ) : ℕ :=
  3*((shortY d+1)+900*d-2*d*i)^2 + (if i=0 then 0 else 6*e*((shortY d+1)-d*i)*(901-i))

theorem maxLevel {d:ℕ} (p:90≤d) : (shortY d) / d ≤ 622 := by
  have h : 50119/d < 557 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have t : shortY d < (50119/d + 1)*d := by
    unfold shortY
    have := Nat.mul_pos (Nat.succ_pos (50119/d)) (show 0 < d by omega)
    exact Nat.sub_lt this (by decide)
  have := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr t
  omega

private theorem telescopes (d e:ℕ) (p:90≤d) (l:ℕ) (cap:l≤(shortY d) / d) :
    (∑ i∈range (l+1), term d e i)+sqPaid d e l=sqTop d e l := by
  induction l with
  | zero => simp [term,sqPaid,sqTop];ring
  | succ l ih =>
    have deg:d*(l+1)≤(shortY d):=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp cap
    have short:l+1≤901 := le_trans cap ((maxLevel p).trans (by decide))
    have top:2*d*(l+1)≤(shortY d+1)+900*d:=by
      have:=Nat.mul_le_mul_right d ((cap.trans (maxLevel p)))
      nlinarith
    rw [sum_range_succ]
    have prev:=ih (by omega)
    rw [term,if_neg (by omega)]
    unfold sqTop sqPaid at *
    dsimp only at *
    zify [deg,short,top,show d*(l+1)≤(shortY d+1) by omega] at prev ⊢
    linear_combination prev

theorem terms_bound (d:ℕ) (p:90≤d) (hi:d≤6000) :
    ∑ i∈ range ((shortY d) / d+1), term d (e0 d) i ≤
      6*(e0 d)*(priceY d) + discount d (e0 d) ((shortY d) / d) := by
  have eq:=telescopes d (e0 d) p _ le_rfl
  have bound:=(tested d p hi).2
  omega
end

section
theorem source {s : Shape} {y : ℕ} {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {W:ℕ} (a:P ∈ rectEvaluated Crt word s W (box y)) : Rows P s.B s.J 435000 y := by
  have cap := K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W (box y) a)
  have x:= KoalaRect.rectEvaluated_axis Crt word a
  refine ⟨(jetDegree_le ..).mpr (fun j i n=>(cap j i n).1),?_,
    (axis_le ..).mpr (fun j i=>x j i 0), (axis_le ..).mpr (fun j i=>x j i 1)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_contra hn
  exact hj.not_ge (cap j i hn).2.1

theorem retained {s : Shape} {y : ℕ} {h:ℕ} (lhs:0<h) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179526 envelope q)
    (fits : TerminalBanks.inside s envelope) (small : s.m*179526<K1.p)
    {W:ℕ} (w:W<s.m*179526)
    (a:P ∈ rectEvaluated Crt word s W (box y)) :
    OrderAt q P (rectPower 179526 h s W) := by
  let r:=(s.m*179526-1-W)/(2*h)
  have eq:rectPower 179526 h s W=r+1:=Nat.add_comm ..
  have can:r+1<K1.p:=by
    have t : r≤s.m*179526-1-W:=Nat.div_le_self ..
    omega
  have cut : W+2*h*r < s.m*179526 := by
    have t:r*(2*h) ≤ s.m*179526-1-W:=Nat.div_mul_le_self ..
    rw [mul_comm (2*h)]
    omega
  rw [eq]
  exact TerminalBanks.retained_order Crt word geo pass
    fits can cut
    (KoalaRect.rectEvaluated_le Crt word s W (box y) a)
end

section
variable {G:Pade.Row SeedField} {b j x y k:ℕ}

theorem small_once (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    (hz:2510≤axisDegree H 1) (tiny:axis N.poly 1≤90) (sh:Rows P 4104 900 435000 49519)
    (ord:OrderAt q P k) (hard:51<k) : N.poly∣P := by
  apply proj_zero N gp sh.top
  by_contra nz
  have pc: H^k ∣ proj N 900 P :=
    h.2 P 900 k sh.top (by simpa using ord)
  obtain ⟨D0,eq⟩:=pc
  have dn:D0≠0:=right_ne_zero_of_mul (eq ▸ nz)
  have cut := (proj_width N gp sh le_rfl).2.2
  rw [eq,axisDegree_mul (pow_ne_zero _ h.1.primitive.ne_zero) dn,axisDegree_pow h.1.primitive.ne_zero] at cut
  have cost:=Nat.mul_le_mul_left k hz
  omega

theorem power_small (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    (hz:2510≤axisDegree H 1) (tiny:axis N.poly 1≤90) (sh:Rows P 4104 900 435000 49519)
    (ord:OrderAt q P k) (t:ℕ) (less:t≤k-51) : N.poly^t∣P := by
  induction t with
  | zero=>simp
  | succ t ih=>
    obtain ⟨Q,eq⟩:=ih (by omega)
    by_cases qn:Q=0
    · simp [eq,qn]
    have c := (reduced N gp t sh eq qn).2.2.2
    have d:=small_once N gp h hz tiny (c.mono (Nat.sub_le ..) (Nat.sub_le ..) le_rfl (Nat.sub_le ..))
      (N.remaining_order gp t k eq ord) (by omega)
    rw [eq,pow_succ]
    exact mul_dvd_mul_left _ d

theorem small_cut (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    (hz:2510≤axisDegree H 1) (tiny:axis N.poly 1≤90) (grade:7≤G.graphDegree)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4104 900 435000 49519)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ area 49519*low k := by
  let t:=k-51
  obtain ⟨f,inj,eq⟩:= quotient_map V.subtype V.subtype_injective (pow_ne_zero t N.primitive.ne_zero)
    (fun p=>power_small N gp h hz tiny (shape p.val p.property) (ord p.val p.property) t le_rfl)
  rw [←LinearMap.finrank_range_of_inj inj]
  by_cases out:900<t
  · have z:∀ Q∈f.range,Q=0 := by
      rintro _ ⟨p,rfl⟩
      by_contra pn
      exact out.not_ge (reduced N gp t (shape p.val p.property) (eq p) pn).1
    rw [done_zero z];omega
  have cap:∀ Q∈f.range,Rows Q (4104-7*t) (900-t) 435000 49519:=by
    rintro _ ⟨p,rfl⟩
    by_cases pn:f p=0
    · rw [pn];exact Rows.zero
    have m:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.2.2
    have lb:=Nat.mul_le_mul_left t grade
    rw [Nat.mul_comm t 7] at lb
    exact m.mono (by omega) le_rfl le_rfl (by omega)
  change finrank FX f.range ≤ area 49519*(∑ i∈range (901-t),(4105-7*t-i))
  refine grade_bound f.range cap (901-t) (by omega) (fun i=>4105-7*t-i) ?_
  rintro _ ⟨p,rfl⟩ i _ nz
  have pn:f p≠0:=by intro he;rw [he] at nz;simp at nz
  have d:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.1
  have lb:=Nat.mul_le_mul_left t grade
  have m:=(cap _ ⟨p,rfl⟩).cap i nz
  omega
end

section
variable {G:Pade.Row SeedField} {b x d e k t:ℕ}
structure Shelf (q:Surface) (V:Submodule FX Jet) (b x d k t:ℕ):Prop where
  shape : ∀ P∈V,Rows P b (900-t) x ((shortY d)-d*t)
  ord : ∀ P∈V, OrderAt q P (k-t)
  capped : ∀ P∈V,P≠0→d*t≤(shortY d)

theorem shrink (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    {V:Submodule FX Jet} (h:Shelf q V b x d k t)
    (Q:Jet) (eq:(N.poly*Q)∈V) (nz:Q≠0) :
    d*(t+1)≤(shortY d) ∧ Rows Q b (900-(t+1)) x ((shortY d)-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
  have cap:=h.capped _ eq (mul_ne_zero N.primitive.ne_zero nz)
  have heq : N.poly*Q=N.poly^1*Q:=by rw [pow_one]
  have z:=reduced N gp 1 (h.shape _ eq) heq nz
  have order:=N.remaining_order gp 1 _ heq (h.ord _ eq)
  simp only [one_mul,dd] at z
  rw [Nat.mul_succ]
  refine ⟨by omega,z.2.2.2.mono (Nat.sub_le ..) (by omega) le_rfl (by omega),?_⟩
  rwa [←Nat.sub_sub]

def wide (N:Native G) (b x:ℕ) : ℕ := (b+900*G.graphDegree+1)*(x+900*axis N.poly 0+1)

set_option backward.isDefEq.respectTransparency true in
private theorem nullity (U:Submodule FX Jet) [Module.Finite FX U] (f:U→ₗ[FX] Equation) :
    finrank FX f.range + finrank FX f.ker = finrank FX U := by
  have ht := LinearMap.finrank_range_add_finrank_ker (K:=FX) (V:=↥U) (V₂:=Equation) f
  exact ht

theorem step (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d) (ok:t≤(shortY d)/d) (less:t<k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧ Shelf q V' b x d k (t+1) ∧
      finrank FX V ≤ wide N b x * bill d e k t + finrank FX V' := by
  let f:V→ₗ[FX] Equation :=(proj N (900-t)).comp V.subtype
  let ker:f.ker→ₗ[FX] Jet:=V.subtype.comp f.ker.subtype
  have ki : Function.Injective ker:=V.subtype_injective.comp f.ker.subtype_injective
  have dvd (p:f.ker) : N.poly∣ker p :=
    proj_zero N gp (w.shape p.val.val p.val.property).top (LinearMap.mem_ker.mp p.property)
  obtain ⟨g,inj,eq⟩:=quotient_map (V:=↥f.ker) ker ki N.primitive.ne_zero dvd
  have good (Q:Jet) (v:Q∈g.range) (nz:Q≠0) :
      d*(t+1)≤(shortY d) ∧ Rows Q b (900-(t+1)) x ((shortY d)-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
    obtain ⟨p,rfl⟩:= v
    exact shrink N gp dd w _ (by rw [←eq];exact p.val.property) nz

  refine ⟨g.range,inferInstance,⟨?_,?_,fun P p n=>(good P p n).1⟩,?_⟩
  · intro P p
    by_cases pn:P=0
    · rw [pn];exact Rows.zero
    exact (good P p pn).2.1
  · intro P p
    by_cases pn:P=0
    · rw [pn];intro z m _;simp [fibreRow]
    exact (good P p pn).2.2
  · have ln : finrank FX f.range + finrank FX f.ker = finrank FX V :=
      nullity V f
    rw [←ln,LinearMap.finrank_range_of_inj inj]
    apply Nat.add_le_add_right
    have est:=proj_rank N gp h hy (Nat.sub_le ..) V w.shape w.ord
    rw [dd] at est
    have ts:t≤900:=ok.trans ((maxLevel lo).trans (by decide))
    have cap:d*t≤(shortY d):=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp ok
    have dj:(900-t)*d+t*d=900*d:=by
      rw [←Nat.add_mul,Nat.sub_add_cancel ts]
    have eq:(shortY d)-d*t+(900-t)*d+1-e*(k-t)=bill d e k t:=by
      rw [Nat.mul_comm t d] at dj
      rw [bill,if_pos less,Nat.mul_assoc 2 d t];omega
    rw [eq] at est
    exact est
end

section
variable {G:Pade.Row SeedField} {b x d e k t:ℕ}

theorem count_tail (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d) {t:ℕ} (ok:t≤k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    finrank FX V ≤ wide N b x * tailBill d e k t := by
  by_cases live:t≤(shortY d)/d
  · have cut:tailBill d e k t = bill d e k t + tailBill d e k (t+1) :=
      (Finset.sum_eq_sum_Ico_succ_bot (f:=bill d e k) (by omega: t<(shortY d)/d+1))
    rw [cut,mul_add]
    rcases Nat.eq_or_lt_of_le ok with last|next
    · have r:=col_bound V w.shape
      have l:t≤900:=live.trans ((maxLevel lo).trans (by decide))
      have c:d*t≤(shortY d):=by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp live
      have eq:((shortY d)-d*t+1)*(900-t+1) = bill d e k t:=by
        rw [bill,if_neg (by omega),if_pos last]
        congr 1 <;>omega
      rw [eq] at r
      apply le_add_right
      unfold wide
      exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    · obtain ⟨V',f',w',cost⟩:=step N gp dd h hy lo live next w
      exact cost.trans (Nat.add_le_add_left (count_tail (t:=t+1) (V:=V') N gp dd h hy lo next w') _)
  · have z:∀ P∈V,P=0:=by
      intro P pv
      by_contra pn
      have cap:=w.capped _ pv pn
      rw [mul_comm] at cap
      exact live ((Nat.le_div_iff_mul_le (by omega)).mpr cap)
    rw [done_zero z];omega
termination_by k-t

theorem high_cut {b₀ : ℕ} (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b₀ 900 435000 (shortY d))
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ (b₀+1)*435001*high d e k := by
  apply finite_rank_or_zero
  intro instanceV
  refine scale_out _ _ (900*G.graphDegree) (900*axis N.poly 0) _ _ ?_
  intro t
  obtain ⟨V',f',dim,sh,good⟩:=boost V shape ord t
  let w:Shelf q V' (b₀+t*(b₀+1)) (435000+t*(435000+1)) d k 0 :=
    ⟨by simpa using sh,good,by simp⟩
  have est:=count_tail N gp dd h hy lo (Nat.zero_le _) w
  rw [←dim]
  simpa only [wide,tailBill,Nat.Ico_zero_eq_range,high,
    show b₀+t*(b₀+1)+900*G.graphDegree+1=(t+1)*(b₀+1)+900*G.graphDegree by ring,
    show 435000+t*(435000+1)+900*axis N.poly 0+1=(t+1)*435001+900*axis N.poly 0 by ring] using est
end

section
private theorem decrement (m e K:ℕ) :
    2*e*(∑ k∈range K,(m-e*(k+1))) + e*(m-e) ≤ m^2 := by
  induction K generalizing m with
  | zero =>
    simp only [sum_range_zero, mul_zero, zero_add, pow_two]
    by_cases hm : e ≤ m
    · exact Nat.mul_le_mul hm (Nat.sub_le ..)
    · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ e)]
  | succ K ih =>
    rw [sum_range_succ']
    have eq (k:ℕ) : m-e*(k+1+1)=m-e-e*(k+1) := by
      rw [Nat.sub_sub];congr 1;ring
    simp only [eq,Nat.zero_add,mul_one]
    have h:=ih (m-e)
    by_cases hm : e ≤ m
    · have hsub := Nat.sub_add_cancel hm
      have hsplit : m - e ≤ e + (m - e - e) := by omega
      have hmul := Nat.mul_le_mul_left e hsplit
      have hsquare : m^2 = (m-e)^2 + 2*e*(m-e) + e^2 := by
        calc
          m^2 = ((m-e)+e)^2 := by rw [hsub]
          _ = _ := by ring
      nlinarith only [h, hmul, hsquare]
    · have hz : m - e = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [hz]

private theorem billBound (d e K i:ℕ) :
    6*e*(∑ k∈range K, bill d e (k+1) i) + discountAt d e i ≤ term d e i := by
  let m:=(shortY d+1)+900*d-2*d*i
  let a:=if i=0 then 0 else ((shortY d+1)-d*i)*(901-i)
  let f (k:ℕ):=if i≤k then m-e*(k+1-i) else 0
  have sm:(∑ k∈range K,bill d e (k+1) i) ≤ (∑ k∈range K,f k)+a:=by
    calc
      _ ≤ ∑ k∈range K,(f k + if k=i-1 then a else 0) := by
        apply sum_le_sum
        intro k _
        unfold f m bill a
        split_ifs <;> first | omega | simp
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        split <;>omega
  have sf : (2*e)*(∑ k∈range K,f k) + e*(m-e) ≤ m^2 := by
    have grow:(∑ k∈range K,f k)≤(∑ k∈range (i+K),f k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _=>Nat.zero_le _
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ grow) _).trans ?_
    have base:(∑ k∈range i,f k)=0:=by
      apply sum_eq_zero
      intro k hk
      exact if_neg (Nat.not_le_of_lt (mem_range.mp hk))
    have step(k:ℕ):f (i+k)=m-e*(k+1):=by
      unfold f
      rw [if_pos (by omega),show i+k+1-i=k+1 by omega]
    rw [sum_range_add,base,zero_add]
    simp only [step]
    exact decrement _ _ _
  have pay:term d e i=3*m^2+6*e*a:=by unfold term a m;split_ifs <;>ring
  rw [pay]
  change 6*e*(∑ k∈range K, bill d e (k+1) i) + 3*e*(m-e) ≤ _
  have hs := Nat.mul_le_mul_left (6*e) sm
  nlinarith

private theorem discount_le (d e l : ℕ) :
    discount d e l ≤ ∑ i ∈ range (l + 1), discountAt d e i := by
  calc
    _ = ∑ _i ∈ range (l + 1), discountAt d e l := by
      simp [discount, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have he : i ≤ l := Nat.le_of_lt_succ (mem_range.mp hi)
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ he) _) _)

theorem e0_cap (d:ℕ) : 2510 ≤ e0 d ∧ 2*d ≤ e0 d ∧ (e0 d=2510 ∨ e0 d=2*d) := by
  unfold e0
  by_cases h:2*d≤2510
  · rw [Nat.ble_eq_true_of_le h]; simp [h]
  · have ne:Nat.ble (2*d) 2510=false:=by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    rw [ne];simp;omega

theorem highBound (d K:ℕ) (lo:90≤d) (hi:d≤6000) :
    ∑ k∈range K,high d (e0 d) (k+1) ≤ (priceY d) := by
  have p := (e0_cap d).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<6*e0 d by omega)
  simp only [high]
  rw [sum_comm,mul_sum]
  have bills := sum_le_sum (s := range ((shortY d) / d + 1)) fun i _ => billBound d (e0 d) K i
  rw [sum_add_distrib] at bills
  have saved := discount_le d (e0 d) ((shortY d) / d)
  have available := terms_bound d lo hi
  omega
end

section
open HelperWindowGrouping (sumCount sumCount_eq)
open Mix86 (tail tail_le)

private def lowFast (i:ℕ) : ℕ :=
  let t:=i+1-51
  Mix86.tail (4105-7*t) (901-t) 0 0 0 0

private theorem lowOne (i:ℕ) : low (i+1) ≤ lowFast i := by
  let t:=i+1-51
  have est:=Mix86.tail_le (4105-7*t) (901-t) 0 0 0 0 le_rfl
  simp only [zero_mul,Nat.sub_zero] at est
  exact est

theorem lowBound : ∑ k∈range 1021, low (k+1) ≤ 899826471 := by
  have est : sumCount lowFast 1021 ≤ 899826471 := by decide +kernel
  rw [sumCount_eq] at est
  exact (sum_le_sum (fun k _=>lowOne k)).trans est

private theorem count_yes (n k:ℕ) :
    (∑ i∈range k, if i+1≤n then (4105:ℕ) else 0) ≤ n*4105 := by
  have cut:(∑ i∈range (min n k), if i+1≤n then (4105:ℕ) else 0)=
      (∑ i∈range k, if i+1≤n then (4105:ℕ) else 0):=by
    apply sum_subset (range_mono (min_le_right ..))
    intro i hi skip
    simp only [mem_range] at hi skip
    rw [if_neg (by omega)]
  rw [←cut]
  calc
    _ ≤ ∑ _i∈range (min n k), (4105:ℕ) := sum_le_sum fun _ _=>by split <;>omega
    _ = min n k *4105 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (min_le_left ..)

theorem twinBound : ∑ k∈range 1021,twin (k+1) ≤ 901535995 := by
  have est : sumCount (fun i=>(i/2+19)*4105) 901 ≤ 901535995 := by decide +kernel
  rw [sumCount_eq] at est
  simp only [twin]
  rw [sum_comm]
  exact (sum_le_sum fun i _=>count_yes (i/2+19) 1021).trans est
end

section
open SpreadInterval (D maxOrder)
open HelperWindowPrefix (volume)
open _root_.Research6969

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:rectDebit lo nodes moment U+KoalaRect.area U*(2*lo)*sum<KoalaRect.area U*raw s A lo)
    (last:rectDebit hi nodes moment U+KoalaRect.area U*(2*hi)*sum<KoalaRect.area U*raw s A hi) :
    rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*KoalaRect.area U*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+KoalaRect.area U*(2*t)*sum=KoalaRect.area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : KoalaRect.area U*raw s A t =
      KoalaRect.area U*raw s A lo+(t-lo)*(KoalaRect.area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h
  rwa [charge,supply h left right]

def nodes : ℕ := 780113223614464
def moment : ℕ := 7866172868362
private theorem nodes_ok : P1_7_1.nodeRows plan ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows plan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (plan.m - 2*plan.J) plan.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_ok : P1_7_1.groupedPoleMoment plan.B plan.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)


def highNodes : ℕ := 794969684312064
def highMoment : ℕ := 8121946626507

private theorem high_nodes_ok : P1_7_1.nodeRows highPlan ≤ highNodes := by
  have rank := P1_7_1_2.six_nodeRows highPlan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (highPlan.m - 2*highPlan.J) highPlan.J =
      6 * highNodes := by decide
  rw [closed] at rank
  omega

private theorem high_pole_ok : P1_7_1.groupedPoleMoment highPlan.B highPlan.J ≤ highMoment :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

theorem first (y : ℕ) (hy : 50119 ≤ y) :
    rectDebit 2390 highNodes highMoment (box y) + area y*(2*2390)*budget <
      area y*volume (highPlan.m*179526) highPlan.B highPlan.J (D-2390) := by
  rw [show volume (highPlan.m*179526) highPlan.B highPlan.J (D-2390) =
    799762259580603 by decide +kernel]
  change 435001*(y+1)*highNodes + 2390*(435000+y+2)*highMoment +
    area y*(2*2390)*budget < area y*799762259580603
  unfold highNodes highMoment area budget
  omega

theorem last (y : ℕ) (hy : 50119 ≤ y) :
    rectDebit 2619 highNodes highMoment (box y) + area y*(2*2619)*budget <
      area y*volume (highPlan.m*179526) highPlan.B highPlan.J (D-2619) := by
  rw [show volume (highPlan.m*179526) highPlan.B highPlan.J (D-2619) =
    801507335585418 by decide +kernel]
  change 435001*(y+1)*highNodes + 2619*(435000+y+2)*highMoment +
    area y*(2*2619)*budget < area y*801507335585418
  unfold highNodes highMoment area budget
  omega

theorem charged {s : Shape} {nodes moment K : ℕ} (y charge : ℕ) (yu : y ≤ 56000)
    (axes : s.U = 491000) (fits : TerminalBanks.inside s envelope)
    (scalar : s.m*179526 < K1.p) (kcap : maxOrder s 34 = K)
    (nodeCap : P1_7_1.nodeRows s ≤ nodes) (poleCap : P1_7_1.groupedPoleMoment s.B s.J ≤ moment)
    {lo h : ℕ}
    (pos : 0 < lo) (left : lo ≤ h) (right : h ≤ 2619)
    (full : s.B*(D-lo) ≤ s.m*179526)
    (first : rectDebit lo nodes moment (box y) + area y*(2*lo)*charge <
      area y*volume (s.m*179526) s.B s.J (D-lo))
    (last : rectDebit 2619 nodes moment (box y) + area y*(2*2619)*charge <
      area y*volume (s.m*179526) s.B s.J (D-2619))
    {Dt:PoleData h} (Crt:CRTLift Dt) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179526 envelope q)
    (prod:ProjectedProduct {q} H) (deg:34≤H.natDegree)
    (scale:ℕ) (price:ℕ→ℕ)
    (live:∀ W<s.m*179526, rectPower 179526 h s W ≤ K →
      finrank FX (rectEvaluated Crt word s W (box y)) ≤ scale*price (rectPower 179526 h s W))
    (account:scale*(∑ k∈range K,price (k+1)) ≤ area y*charge):False := by
  let A:=179526
  let U:=box y
  let e:=34
  let f:=H
  let hi:=2619
  have hp:0<h:=by omega
  have hl:h≤131070:=by omega
  have hc:h<K1.p:=by change h<2130706433;omega
  have ep:0<e:=by decide
  have top:0<s.m*A:=Nat.mul_pos fits.1 (by decide)
  have small:s.m*A<K1.p:=scalar
  have hbox:U 0+U 1≤s.U:=by rw [axes]; change 435000+y ≤ 491000; omega
  have bs:s.B<K1.p:=fits.2.1.trans_lt (by decide)
  have wide:s.B*(D-lo)≤s.m*A:=full
  have width:s.B*(D-h)≤s.m*A:=(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left left D)).trans wide
  have narrow:s.J<D-hi:=fits.2.2.1.trans_lt (by decide)
  have hiD:hi<D:=by decide
  have geoA:∀ p∈({q}:Finset Surface),Parent p:=by simpa using geo
  have passA:∀ p∈({q}:Finset Surface),TerminalBanks.Pass Crt word A envelope p:=by simpa using pass
  let N:=s.m*A
  have recover:N-1+1=N:=Nat.sub_add_cancel (show 1 ≤ N from top)
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  have far (W:ℕ) (inside:W<s.m*A) (past:maxOrder s e<rectPower A h s W) : F W=0 := by
    have bounded : finrank FX (rectEvaluated Crt word s W U) ≤ KoalaRect.rectCapacity A h s e U (fun _=>0) W := by
      apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geoA (fun q hq=>passA q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    rw [SpreadWindow.rect_zero A h e W s U (by omega) ep past] at bounded
    exact Nat.eq_zero_of_le_zero bounded

  rw [show maxOrder s e = K from kcap] at far
  have estimate:=SpreadBucket.sum_by_order (s:=s) (A:=A) (K:=K) (scale:=scale) hp F price live far
  have cap:∑ W∈range (s.m*A), F W ≤ area y*(2*h)*charge := by
    refine estimate.trans ?_
    rw [mul_right_comm scale,mul_right_comm (area y)]
    exact Nat.mul_le_mul_right _ account
  have rlo : volume (s.m*A) s.B s.J (D-lo) = raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,D,Nat.mul_comm (131071-lo)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hi)]
  rw [rlo] at first
  rw [rhi] at last
  have first' : rectDebit lo nodes moment U + KoalaRect.area U*(2*lo)*charge <
      KoalaRect.area U*raw s A lo := first
  have last' : rectDebit hi nodes moment U + KoalaRect.area U*(2*hi)*charge <
      KoalaRect.area U*raw s A hi := last
  have contra := endcheck left right hiD.le wide first' last'
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra
end

section
theorem multiple {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q r : Surface} (geo : Parent q) (geo' : Parent r)
    (pass : TerminalBanks.Pass Crt word 179526 envelope q)
    (pass' : TerminalBanks.Pass Crt word 179526 envelope r)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    (de : 34 ≤ H.natDegree) (hz : 2510 ≤ KoalaRect.axisDegree H 1)
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w) : False := by
  refine charged (s:=plan) (K:=1021) 50119 901535995 (by decide) (by decide)
    (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
    nodes_ok pole_ok (by decide) lo hi
    (by decide) (by decide +kernel) (by decide +kernel)
    Crt word geo pass prod de (area 50119) twin ?_ (Nat.mul_le_mul_left _ twinBound)
  intro W win _
  let k := rectPower 179526 h plan W
  let V := rectEvaluated Crt word plan W (box 50119)
  have shape (P:Jet) (m:P∈V) := source (s:=plan) Crt word m
  refine grade_bound V shape 901 le_rfl (fun i=>if k ≤ i / 2 +19 then 4105 else 0) ?_
  intro P pv i cap nz
  have pay : H^(k-i/2) ∣ P.coeff i :=
    two_slope prod irr hit bad neq (retained (by omega) Crt word geo pass (by unfold TerminalBanks.inside; decide) (by decide) win pv)
      (retained (by omega) Crt word geo' pass' (by unfold TerminalBanks.inside; decide) (by decide) win pv) i cap
  obtain ⟨R,t⟩:=pay
  have rn : R≠0:=right_ne_zero_of_mul (t ▸ nz)
  have hc : axisDegree (P.coeff i) 1 ≤ 50119 := (shape P pv).axcap i 1
  rw [t,axisDegree_mul (pow_ne_zero _ prod.primitive.ne_zero) rn,axisDegree_pow prod.primitive.ne_zero] at hc
  have est:=Nat.mul_le_mul_left (k-i/2) hz
  have c := (shape P pv).cap i nz
  rw [if_pos (by omega)]
  change (P.coeff i).natDegree + i ≤ 4104 at c
  omega
end

section
theorem single {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179526 envelope q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 34 ≤ H.natDegree)
    (hz : 2510 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12000)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal) :
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal := by
  obtain ⟨G',pp,N',own,dd⟩:=compressed geo prod N gp owner (by omega)
  by_cases small:G'.graphDegree≤6
  · exact ⟨G',pp,small,N',own⟩
  exfalso
  obtain ⟨F,witness⟩:=NativeWitnessBank.exists_witnessed N' pp
    (Finset.singleton_nonempty q) (by simpa using geo) (by simpa using own)
  have assoc : Associated F H := by
    have d : H ∣ F := cut_ground prod (witness.1.vanishes q (mem_singleton_self _))
    have r : F ∣ H := cut_ground witness.1 (prod.vanishes q (mem_singleton_self _))
    exact associated_of_dvd_dvd r d
  have wh:NativeWitnessBank.witnessed N' {q} H := by
    refine ⟨prod,?_⟩
    intro P j k cap ord
    exact assoc.symm.pow_pow.dvd.trans (witness.2 P j k cap ord)
  by_cases flat:axis N'.poly 1≤90
  · refine charged (s:=plan) (K:=1021) 49519 899826471 (by decide) (by decide)
      (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
      nodes_ok pole_ok (by decide) lo hi (by decide) (by decide +kernel) (by decide +kernel)
      Crt word geo pass prod de (area 49519) low ?_ (Nat.mul_le_mul_left _ lowBound)
    intro W win _
    exact small_cut N' pp wh hz flat (by omega) _
      (fun P p=>source Crt word p)
      (fun P p=>retained (by omega) Crt word geo pass
        (by unfold TerminalBanks.inside; decide) (by decide) win p)
  · let d:=axis N'.poly 1
    have level:e0 d≤axisDegree H 1:=by
      rcases (e0_cap d).2.2 with a|a
      · rwa [a]
      · rw [a];exact dd
    have low:90≤d:=by unfold d;omega
    have upper : d ≤ 6000 := by unfold d;omega
    have yh := (tested d low upper).1
    refine charged (s:=highPlan) (K:=1022) (shortY d) budget yh.2 (by decide)
      (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
      high_nodes_ok high_pole_ok (by decide) lo hi (by decide)
      (first _ yh.1) (last _ yh.1)
      Crt word geo pass prod de (4146*435001) (high d (e0 d)) ?_ ?_
    · intro W win _
      exact high_cut N' pp rfl wh level low _ (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass
          (by unfold TerminalBanks.inside; decide) (by decide) win p)
    · refine (Nat.mul_le_mul_left _ (highBound d 1022 low upper)).trans ?_
      have t : priceY d * 4146 ≤ (shortY d+1)*budget := Nat.div_mul_le_self _ _
      unfold area
      rw [mul_comm 4146, mul_assoc, mul_comm 4146, mul_assoc]
      exact Nat.mul_le_mul_left _ t
end

#print axioms multiple
#print axioms single

end Research6966.AxisNarrow91
end
