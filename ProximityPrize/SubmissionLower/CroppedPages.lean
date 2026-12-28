-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.CroppedDifference
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}


theorem row_bump (x : Shape) (n : ℕ) :
    Banner.tail (Trim.add3 n x) = Banner.tail x+3*n := by
  rw [tail_eq,tail_eq,Trim.slot3]
  simp only [Trim.add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem row_size (h : Clipped.Fits a w z) (q t : ℕ) :
    (Banner.row a w q t).card = (rowC a w z q t).card +
      (Banner.row (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t).card := by
  have hs := Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have := h.deep;omega)
    h.first (fun x => if Banner.tail x+q=t then (1:ℕ) else 0)
  have he (x : Shape) : Banner.tail (Trim.add3 (z+1) x)+q=Banner.tail x+(q+3*(z+1)) := by
    rw [row_bump];omega
  simp only [he,Nat.sub_sub] at hs
  simpa [Banner.row,rowC,Nat.sub_sub] using hs

def volumeC (a w z q t : ℕ) :=
  (if q≤t then vol a w (t-q) else 0) -
    (if q+3*(z+1)≤t then vol (a-(z+1)) (w-3*(z+1)) (t-(q+3*(z+1))) else 0)

theorem vol_eqC (h : Clipped.Fits a w z) (q t : ℕ) :
    (rowC a w z q t).card=volumeC a w z q t := by
  rw [volumeC,←volume h.tall,←volume h.small,←slices,←slices,row_size h,Nat.add_sub_cancel]

def countC (a w z b u q t : ℕ) :=
  volumeC a w z 0 t-volumeC (a-b) (w-u) (z-2) q t

def totalC (a w z b u q i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => countC a w z b u q t*bdr u q i x xs t) (w+1)

theorem totalC_eq (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a-b) (w-u) (z-2)) (q i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w+1),incrementC a w z b u q t*bdr u q i x xs t =
      totalC a w z b u q i x xs := by
  rw [totalC,Contact.loop_eq]
  simp_rw [incrementC,countC,vol_eqC ha,vol_eqC ht]

def fitsTest (a w z : ℕ) :=
  Nat.ble w a && Nat.ble (3*(z+1)) w && Nat.ble (poleFast (a-(z+1)) (w-3*(z+1))) (poleFast a w)

theorem fits_sound (h : fitsTest a w z=true) : Clipped.Fits a w z := by
  simp only [fitsTest, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

structure PageC (b u a w z l e c : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : Clipped.Fits a w z
  residual : Clipped.Fits (a-b) (w-u) (z-2)
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Suitable b u a w l e u t (r t)

theorem pageC {x : ℕ} {xs : List Node}
    (h : pageTest b u a w l e i x xs=true)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : totalC a w z b u u i x xs≤c) :
    PageC b u a w z l e c := by
  simp only [pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,_,_⟩,hn⟩,hc⟩ := h
  have ha := fits_sound hf₁
  have ht := fits_sound hf₂
  refine ⟨hf,hb,hl,hh,he,ha,ht,bdr u u i x xs,?_,fun t hw => bdr_sound he le_rfl hw hc hn⟩
  exact (totalC_eq ha ht u i x xs).le.trans hs

end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}


def hotC (a w z : ℕ) :=
  let n := a+2*w
  let v := w-3*(z+1)
  decide (2*w≤a ∧ 3*(z+1)≤w ∧
    costFast a w n = n*massFast a w-1*degFast a w ∧
    costFast (a-z-1) v n = n*massFast (a-z-1) v-1*degFast (a-z-1) v)

def hotCFast (a w z : ℕ) : Bool :=
  let n := a + 2 * w
  let v := w - 3 * (z + 1)
  Nat.ble (2 * w) a && Nat.ble (3 * (z + 1)) w &&
    Nat.beq (costFast a w n) (n * massFast a w - degFast a w) &&
    Nat.beq (costFast (a - z - 1) v n) (n * massFast (a - z - 1) v - degFast (a - z - 1) v)

theorem hotCFast_eq (a w z : ℕ) : hotCFast a w z = hotC a w z := by
  unfold hotCFast hotC
  dsimp only
  simp only [one_mul]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, and_assoc]

theorem hotC_sound (h : hotC a w z=true) : BalancedC a w z (a+2*w) := by
  simp only [hotC,decide_eq_true_eq] at h
  obtain ⟨ha,hw,h₁,h₂⟩ := h
  exact ⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩

def meterTestC (b u a w z m e δ : ℕ) :=
  decide (u=6 ∧ b≤a ∧ u≤w ∧ 2≤z ∧ m≤a-b+2*(w-u)) &&
    hotC (a-b) (w-u) (z-2) &&
    Tests.check (Trim.testStep a w z b u m e δ) (b+u+1)

theorem meter_soundC (h : meterTestC b u a w z m e δ=true) :
    MeterC b u a w z m e δ := by
  simp only [meterTestC,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl,hb,hu,hz,hm⟩,hg⟩,hj⟩ := h
  exact ⟨hb,hu,hz,⟨_,hm,hotC_sound hg⟩,fun _ hx =>
    Trim.checked_step (Tests.checked hj (Nat.lt_succ_of_le hx))⟩

end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}

def GoodC (b u a w z l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z b u n h δ c < creditC l a w z b u n L h

theorem GoodC.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodC b u a w z l m e δ c i i') (h₁ : GoodC b u a w z l m e δ c k k') :
    GoodC b u a w z l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (mass (a-b) (w-u) (z-2))).add
    (OnLine.fixed p q (131071*degC a w z))).add (hh.right (derC a w z))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleC a w z))
  have hs := (((((ht.right (mass a w z)).add (hj.right (mass (a-b) (w-u) (z-2)))).add
    (OnLine.fixed p q (131071*degC (a-b) (w-u) (z-2)))).add
    (hh.right (derC (a-b) (w-u) (z-2)))).scale (l+1)).add (hh.right (poleC (a-b) (w-u) (z-2)))
  exact hr.below.strict hs hp h₀ h₁

theorem GoodC.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132040*b≤ i) (hj : max i (132040*b)≤j)
    (h₀ : GoodC b u a w z l m e δ c i 0) (h₁ : GoodC b u a w z l m e δ c (max i (132040*b)) 969)
    (h₂ : GoodC b u a w z l m e δ c j 0) (h₃ : GoodC b u a w z l m e δ c j 969)
    (hh : h≤969) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodC b u a w z l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := GoodC.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := GoodC.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodC.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def cornerC (b u a w z l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*massC (a-b) (w-u) (z-2)+131071*fullC a w z+h*partC a w z+262144*δ+c)
    +h*extraC a w z <
    (l+1)*(n*massC a w z+L*massC (a-b) (w-u) (z-2)+131071*fullC (a-b) (w-u) (z-2)+
      h*partC (a-b) (w-u) (z-2))+h*extraC (a-b) (w-u) (z-2))

theorem corner_soundC (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a-b) (w-u) (z-2)) (hc : cornerC b u a w z l m e δ c L h=true) :
    GoodC b u a w z l m e δ c L h := by
  unfold GoodC
  dsimp only [debitC,creditC]
  rw [ha.massC,ht.massC,ha.fullC,ht.fullC,ha.partC,ht.partC,ha.extraC,ht.extraC]
  exact of_decide_eq_true hc

end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}

def Block.passesC (b u a w z l d c i : ℕ) (x : Block) :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (d≤e ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    cornerC b u a w z l m e δ c i 0 && cornerC b u a w z l m e δ c (max i (132040*b)) 969 &&
    cornerC b u a w z l m e δ c j 0 && cornerC b u a w z l m e δ c j 969 &&
    meterTestC b u a w z m e δ

def FundsC (b u a w z l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funded b u L h l a w z m e δ c

theorem Block.soundC {x : Block} (p : PageC b u a w z l d c)
    (hx : x.passesC b u a w z l d c i=true) (hh : h≤969) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    FundsC b u a w z l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passesC,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_soundC hm,p.large,p.residual,p.labels,hw,
    GoodC.trapezoid ha hi hj (corner_soundC p.large p.residual h₀)
      (corner_soundC p.large p.residual h₁) (corner_soundC p.large p.residual h₂)
      (corner_soundC p.large p.residual h₃) hh hl hr hd⟩

def PlanC (b u : ℕ) := ∃ a w z l d c,PageC b u a w z l d c ∧
  ∀ h L,h≤969 → (131071+h)*b≤L → L≤(b+u)*178353 → FundsC b u a w z l d c L h

def CoverageC (b u a w z l d c i j : ℕ) :=
  ∀ h L,h≤969 → (131071+h)*b≤L → i≤L → L<j → FundsC b u a w z l d c L h

def packC (b u a w z l d c j : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.passesC b u a w z l d c i && packC b u a w z l d c j (x.top+1) xs

theorem agreeC {xs : List Block} (p : PageC b u a w z l d c)
    (hx : packC b u a w z l d c j i xs=true) : CoverageC b u a w z l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [packC,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [packC,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundC p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem CoverageC.join (h₀ : CoverageC b u a w z l d c i j) (h₁ : CoverageC b u a w z l d c j k) :
    CoverageC b u a w z l d c i k := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with he|he
  · exact h₀ h L hh hd hl he
  exact h₁ h L hh hd he hr

theorem assembleC (p : PageC b u a w z l d c)
    (hg : CoverageC b u a w z l d c (131071*b) ((b+u)*178353+1)) : PlanC b u := by
  refine ⟨a,w,z,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem rejectC {z₀ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : PageC b u₁ a w z₀ l e c)
    (hs : Suitable b u₁ a w l e (Banner.width H) n r)
    (hd : d≤969) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47282*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho⟩ := hs
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
  refine (hcost.toll hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
      hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
  have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47282:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
