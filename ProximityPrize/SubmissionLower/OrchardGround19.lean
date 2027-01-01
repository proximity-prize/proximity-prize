import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.FixedPriorUnion19
import ProximityPrize.SubmissionLower.LinearGateTariff19
import ProximityPrize.SubmissionLower.OrchardSettle19
import ProximityPrize.SubmissionLower.ClusterStart19
import ProximityPrize.SubmissionLower.OrchardTwin19
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.OrchardSupply19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem mid_graph_count[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤19)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤573750000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decomp hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at h₂
  exact h₂
 have hg:=Graph.mid_regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end Aster71
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_graph_count(g:MidConcrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤19)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→secondCost m v≤A):
  (T.card:ℚ)≤573750000000000*A+mid_discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[mid_discard,←hg.mid_convert]
 exact(h.model hg.toRoom).mid_graph_count g.properties (g.jets_at h.inside)
  g.rates (h.mid_unit g.toMidSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H:MvPolynomial Coord E}{b u m n:ℕ}
 {f:Family}{T:Finset K}{y:K→ Coord→E}
def unit19:ℕ:=1000000000000
def naU4(x d:ℕ):=(x+d-1)/d
theorem naU4.mul(x d:ℕ)(hd:0<d):x≤d*naU4 x d:=by
 have hh:=Nat.mod_lt (x+d-1) hd
 have he:=Nat.mod_add_div (x+d-1) d
 unfold naU4
 omega
/-- Cost at the factor's own degree, as in Piece18. -/
def naG0(b u:ℕ):=
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 naU4 (7766500000*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*unit19)
theorem naG0.sound(b u:ℕ):
  mid_projectedCost (max b (u+1):ℕ) u (2*(max b (u+1)-1)) (2*u-1) ≤
   ((unit19*naG0 b u:ℕ):ℚ):=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have hx:7766500000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*unit19*naG0 b u:=
  naU4.mul _ _ (by decide)
 have hx':=(Nat.cast_le (α:=ℚ)).mpr hx
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂] at hx'
 push_cast at hx'
 rw[Nat.cast_mul]
 change mid_projectedCost m u s v≤_
 unfold mid_projectedCost mid_planeFee
 rw[Nat.cast_ofNat]
 linarith only[hx']
theorem Incidence.nd54(h:Incidence f y H b u T)(g:MidConcrete k f y)
  (hp:PolyBox k m H)(hm:m≤1100000000)(hu:0<u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤unit19*naG0 b u:=by
 have ht:=h.mid_projected g hp hm hu hi (le_max_left b (u+1)) (by omega) (by omega)
 exact Nat.cast_le.mp (ht.trans (naG0.sound ..))
private theorem nv7I(hu:0<u)(hw:u≤145):
  mid_projectedCost 335 u 668 (2*u-1)≤((unit19*(1763*u):ℕ):ℚ):=by
 have h₀:1≤(u:ℚ):=by exact_mod_cast hu
 have h₁:(u:ℚ)≤145:=by exact_mod_cast hw
 have h₂:=mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₀)
 have h₃:=mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) (sub_nonneg.mpr h₁))
  (show(0:ℚ)≤8031-12*(145+u) by linarith only[h₁])
 unfold mid_projectedCost mid_planeFee unit19
 rw[Nat.cast_sub (show 1≤2*u by omega)]
 push_cast
 linarith only[h₀,h₂,h₃]
/-- A single linear tariff for every projected component. -/
theorem Incidence.nu7k(h:Incidence f y H b u T)(g:MidConcrete k f y)
  (hp:PolyBox k m H)(hm:m≤1100000000)(hu:0<u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤unit19*(1763*u):=by
 have ht:=h.mid_projected g hp hm hu hi hb (by decide) (by omega)
 exact Nat.cast_le.mp (ht.trans (nv7I hu hw))
def na86(b u:ℕ):=max (b-1) (u-2)
/-- Graph tariffs use the original derivative test, including the exceptional
    second bound only when the index is five. -/
def tiny19(b u n:ℕ):Prop:=
 b≤20∧u≤5 ∧
 573750000000000*firstCost (na86 b u) (↑(u-2:ℕ))+mid_discard b u≤((unit19*n:ℕ):ℚ) ∧
 (u=5→573750000000000*secondCost (na86 b u) (↑(u-2:ℕ))+mid_discard b u≤((unit19*n:ℕ):ℚ))
instance:Decidable (tiny19 b u n):=by unfold tiny19;infer_instance
theorem Full.tiny19(h:Full f y H b u T)(g:MidConcrete k f y)
  (hp:PolyBox k m H)(hm:m≤1100000000)(hc:tiny19 b u n):
  T.card≤unit19*n:=by
 have hl:=h.low
 obtain⟨hb,hu,h₁,h₂⟩:=hc
 have hf:=hp.mid_short hm (h.degree.le.trans (by omega))
 let A:=(((unit19*n:ℕ):ℚ)-mid_discard b u)/573750000000000
 have ha:firstCost (na86 b u) (↑(u-2:ℕ))≤A:=by unfold A;linarith only[h₁]
 have hq (hd:pderiv 2 (pderiv 3 H)≠0) (hv:3≤u-2):
   secondCost (na86 b u) (↑(u-2:ℕ))≤A:=by
  unfold A
  linarith only[h₂ (show u=5 by omega)]
 have ht:=h.mid_graph_count g hf (show u=u-2+2 by omega)
  (show na86 b u≤19 by unfold na86;omega)
  (by omega) (by omega) (by unfold na86;omega) (le_max_right ..) ha hq
 exact(Nat.cast_le (α:=ℚ)).mp (ht.trans_eq (by unfold A;ring))
theorem tiny19.origin(hb:0<b)(ho:(u=3∧b≤12)∨(u=4∧b≤5)):
  tiny19 b u (3130*u):=by
 rcases ho with ⟨rfl,h⟩|⟨rfl,h⟩<;>interval_cases b<;>decide+kernel
end Aster71.Layers
end
end
section
/- AsterMandatory71 -/
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

/-- Use all first-order points, including the points where the chosen
coordinate derivative vanishes but some other derivative does not. -/
def nEC3 (H : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E) :=
  T.filter fun x => H ∉ thick (y x) 2

theorem simple_mass18 (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    (T.card:ℚ)-A*mixed B.a B.b b u b u/2 ≤ (nEC3 H T y).card := by
  let v : J → ℕ := fun x => if H ∈ thick (y x) 2 then 1 else 0
  have ho (x) (hx : x ∈ T) : H ∈ thick (y x) (v x+1) := by
    unfold v
    split
    · assumption
    exact hh.orders x hx
  have hw : 0 < ∑ x ∈ T,(v x+1) := hh.weight.trans_le
    (sum_le_sum fun x _ => Nat.le_add_left 1 (v x))
  have sc : B.Scene H T y (fun x => v x+1) A C :=
    ⟨hh.prime,hh.standard,ho,hw,hh.fixed,hh.mobile,hh.fixed_nonneg,hh.mobile_nonneg⟩
  have hf := B.mem_frame.mp hm.frame
  have hf' : pderiv 3 H ∈ B.frame E b u := B.mem_frame.mpr
    ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
  have h₀ := sc.proper (v:=v) (partial_out hd) hf' (hm.cost b u)
    (fun x hx => Ideal.mem_sup_right (Box.diff_thick 3 (ho x hx)))
  have he : (∑ x ∈ T,v x*(v x+1)) = (T.filter fun x => H ∈ thick (y x) 2).card * 2 := by
    calc
      _ = ∑ x ∈ T, if H ∈ thick (y x) 2 then 2 else 0 := by
        refine sum_congr rfl (fun x _ => ?_)
        unfold v
        split <;> decide
      _ = _ := by rw [←sum_filter,sum_const,smul_eq_mul]
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at h₀
  have hx := card_filter_add_card_filter_not (s:=T) (fun x => H ∈ thick (y x) 2)
  change _ + (nEC3 H T y).card = _ at hx
  rw [←hx,Nat.cast_add]
  linarith only [h₀]

theorem simple_force18 (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(nEC3 H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ nEC3 H T y,F ∈ thick (y x) j) (hz : z < j) :
    H ∣ F := by
  by_contra hn
  let v := fun x => if H ∉ thick (y x) 2 then j else 0
  have hc (x) (hx : x ∈ T) : F ∈ Ideal.span {H} ⊔ thick (y x) (v x) := by
    apply Ideal.mem_sup_right
    unfold v
    split
    · rename_i he
      exact ho _ (mem_filter.mpr ⟨hx,he⟩)
    exact in_thick.mpr (fun _ h => by omega)
  have h₀ := hh.proper (fun h => hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
  have he : (∑ x ∈ T,v x*1:ℕ) = j*(nEC3 H T y).card := by
    simp only [v,mul_one,←sum_filter,sum_const,smul_eq_mul]
    exact mul_comm _ _
  rw [he,Nat.cast_mul] at h₀
  have hi : ((z:ℚ)+1)*(nEC3 H T y).card ≤ j*(nEC3 H T y).card := by
    exact_mod_cast Nat.mul_le_mul_right _ hz
  linarith only [hl,h₀,hi]

theorem simple_power18 (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(nEC3 H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ nEC3 H T y,F ∈ thick (y x) j) :
    H^(j-z) ∣ F := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    by_cases hz : z < j+1
    · obtain ⟨G,rfl⟩ := simple_force18 hm hh hl hf ho hz
      rw [show j+1-z=j-z+1 by omega,pow_succ']
      apply mul_dvd_mul_left
      apply ih (factor_small hf hm.prime.ne_zero)
      intro x hx
      obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
      have he := hh.orders x hx₀
      obtain ⟨n,hen⟩ := Exact.of_ne (y x) hm.prime.ne_zero
      have hlo : 1 ≤ n := hen.order.mp he
      have hhi : ¬2 ≤ n := fun h => hx₁ (hen.order.mpr h)
      have eqn : n = 1 := by omega
      subst n
      exact hen.divide (ho x hx)
    rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ z),pow_zero]
    exact one_dvd _

theorem Prior.of_simple18 (hm : Model B H b u) (hh : B.Scene H S y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) (hs : S ⊆ T)
    (hl : A*mixed B.a B.b b u a w <
      ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u/2)) :
    Prior H T y a w b u z := by
  have hb := hm.degree
  have hu := hm.index
  rw [hm.room.first,one_weight] at hb
  rw [hm.room.second] at hu
  refine ⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho => ?_⟩
  rw [←cap_eq hm.room.toStandard] at hF
  exact simple_power18 hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
    (simple_mass18 hm hh hd) (by positivity))) hF (fun x hx => ho x (hs (mem_filter.mp hx).1))

end Aster71.Layers
end
end

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

namespace Full
variable (h : Full f y H b u T)
include h

theorem simple_prior18 (g : MidSetup f y)
    (hh : mid_slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-mid_discard b u/2)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_simple18 (h.model hg.toRoom) (h.mid_unit g hg) h.derivative h.inside
  rw [hg.mid_convert,hg.mid_convert]
  exact hh

end Full

/-- Store the chosen scale and both rate bounds at all hits of a factor. -/
structure Priced18 (H : MvPolynomial Coord E) (T : Finset K) (y : K → Coord → E)
    (b u : ℕ) (s A : ℚ) where
  box : Box Coord
  scale : ℕ
  gauge : Gauge box b u scale s
  scene : box.Scene H T y (fun _ => 1) (A/(scale:ℚ)^2) (118023/(scale:ℚ))

def bill18 (b u : ℕ) (s A : ℚ) (a w : ℕ) := (A/720)*costM b u s a w

theorem Gauge.price18 (h : Gauge B b u l s) (A : ℚ) (a w : ℕ) :
    (A/(l:ℚ)^2)*mixed B.a B.b b u a w = bill18 b u s A a w := by
  rw [bill18,←h.mixed_eq,←renormalize h.speed.pos]
  ring

namespace Full
variable (h : Full f y H b u T)
include h

theorem prior_price18 (c : Priced18 H T y b u s A)
    (hh : bill18 b u s A a w < ((z:ℚ)+1)*((T.card:ℚ)-bill18 b u s A b u/2)) :
    Prior H f.labels y a w b u z := by
  apply Prior.of_simple18 (h.model c.gauge.toRoom) c.scene h.derivative h.inside
  rw [c.gauge.price18,c.gauge.price18]
  exact hh

theorem intersection_price18 (c : Priced18 H T y b u s A)
    (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G) (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ bill18 b u s A a w := by
  rw [←cap_eq c.gauge.toStandard] at hG
  have he := (h.model c.gauge.toRoom).portion_bound c.scene
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,c.gauge.price18] at he
  exact he

theorem plain_price18 (g : MidSetup f y) :
    Nonempty (Priced18 H T y b u (originRate b u) (118023^2)) := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ⟨⟨B,l,hg,h.mid_unit g hg⟩⟩

theorem solid_price18 (g : MidConcrete k f y)
    (hR : PolyBox k m H) (hm : m ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {H} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (y z) F = 0) :
    Nonempty (Priced18 H T y b u (originRate b u) 7766500000) := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  have hb := hg.band h.toTypeCap h.active
  have hj := g.jets_at h.inside
  have ha := hb.mid_solid g.rates g.properties hj hR hm haux
  refine ⟨⟨B,l,hg,hb.mid_scene g.rates (by decide) hj ?_ ?_ (by norm_num) ha⟩⟩
  · intro z hz
    rw [thick_one,aeval_eq_eval]
    exact h.vanishes z hz
  simpa using card_pos.mpr h.nonempty
end Full

end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field E] [Field k] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Infinite E] [CharP E 2130706433]
  {H D : MvPolynomial Coord E} {B : Box Coord}
  {a w b u n s r t z l m : ℕ}
  {fam : Family} {T S : Finset K} {y : K → Coord → E}

/-- Short auxiliary, with no prior divisor required. -/
def naY9 (b u : ℕ) : Bool :=
  decide (nae3 7619 3284 b u 0 0 0 ≤ 243501402260326)

def fee19 (b u : ℕ) : ℕ :=
  if naY9 b u then 7766500000 else 118023^2

theorem naY9.sound (hb : 0 < b) (hu : 0 < u) (he : naY9 b u) :
    (occupancy 7619 3284 b u 0 0 0 7619:ℚ) < midShortSum := by
  unfold naY9 at he
  rw [decide_eq_true_eq,nal6 hb hu] at he
  refine lt_of_le_of_lt (Nat.cast_le.mpr he) ?_
  norm_num [midShortSum,Contact.Entry.shortSum]

/-- Separate rounding keeps both terms available for intersection estimates. -/
def cut19 (b u a w d : ℕ) :=
  naU4 (fee19 b u * netM18 (vRate u) b u (originRate b u) a w) (720*unit19*d)

def ncH2 (b u z : ℕ) :=
  cut19 b u b u 2 + cut19 b u 144500 63000 (z+1)

theorem cut19.bound (b u a w d : ℕ) (hd : 0 < d) :
    bill18 b u (originRate b u) (fee19 b u) a w ≤
      (d:ℚ)*((unit19:ℚ)*cut19 b u a w d) := by
  have hh : fee19 b u * netM18 (vRate u) b u (originRate b u) a w ≤
      720*unit19*d*cut19 b u a w d := naU4.mul _ _ (by unfold unit19;positivity)
  have he := (Nat.cast_le (α:=ℚ)).mpr hh
  push_cast at he
  have hs : 33*vRate u ≤ originRate b u := le_max_left _ _
  rw [nag6 (u:=u) hs] at he
  unfold bill18 costM
  unfold nad6 at he
  linarith only [he]

namespace Full
variable (h : Full fam y H b u T)
include h

theorem chosen19 (g : MidConcrete k fam y)
    (hR : PolyBox k m H) (hm : m ≤ 1100000000) :
    Nonempty (Priced18 H T y b u (originRate b u) (fee19 b u)) := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  have hb := hg.band h.toTypeCap h.active
  have hj := g.jets_at h.inside
  have ha : RateCap (B.chart E) (Ideal.span {H}) T y (fun _ => 1) 2
      ((fee19 b u:ℚ)/(l:ℚ)^2) := by
    unfold fee19
    split
    · rename_i hh
      have h₀ := naY9.sound h.degree_pos (lt_of_lt_of_le (by decide) h.low) hh
      have hx := g.supply'.auxiliary (Prior.none _ _ _ _ 0)
        h.toTypeCap h.derivative (h.coprime (D:=1) (by simp)) (by decide) h₀
      obtain ⟨F,hF,hf,_,hs,hv⟩ := hx.subset h.inside
      have hcut := hb.mid_solid g.rates g.properties hj hR hm ⟨F,hF,hf.trans (by decide),hs,hv⟩
      exact hcut.mono (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact (hb.mid_ordinary g.rates (by decide) hj).mono
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨⟨B,l,hg,hb.mid_scene g.rates (by decide) hj ?_ ?_ (by positivity) ha⟩⟩
  · intro z hz
    rw [thick_one,aeval_eq_eval]
    exact h.vanishes z hz
  simpa using card_pos.mpr h.nonempty

theorem no0c (g : MidConcrete k fam y) (hR : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : unit19*ncH2 b u z < T.card) :
    Prior H fam.labels y 144500 63000 b u z := by
  obtain ⟨c⟩ := h.chosen19 g hR hm
  apply h.prior_price18 c
  have he := (Nat.cast_lt (α:=ℚ)).mpr hh
  unfold ncH2 at he
  push_cast at he
  have hx := cut19.bound b u b u 2 (by decide)
  have hz := cut19.bound b u 144500 63000 (z+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hz
  rw [Nat.cast_ofNat] at hx
  refine lt_of_le_of_lt hz (mul_lt_mul_of_pos_left ?_ (by positivity))
  linarith only [he,hx]

theorem intersection19 (g : MidConcrete k fam y) (hR : PolyBox k m H) (hm : m ≤ 1100000000)
    (hD : D ∈ flat.frame E a w) (hn : ¬H ∣ D) (hh : ∀ x ∈ T,eval (y x) D = 0) :
    T.card ≤ unit19*cut19 b u a w 1 := by
  obtain ⟨c⟩ := h.chosen19 g hR hm
  have hx := (h.intersection_price18 c hD hn hh).trans (cut19.bound b u a w 1 (by decide))
  apply (Nat.cast_le (α:=ℚ)).mp
  simpa using hx

end Full
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
variable{a w b u c d r t z n:ℕ}
theorem nkR4(a w:ℕ)(hb:b≤c)(hu:u≤d):
  debit a w c d≤debit a w b u:=by
 unfold debit
 split
 · rename_i h
   rw[if_pos (And.intro (hb.trans h.1) (hu.trans h.2))]
   rw[←flat.frame_rank ℚ,←flat.frame_rank ℚ]
   exact Submodule.finrank_mono
    (flat.frame_mono (Nat.sub_le_sub_left hb _) (Nat.sub_le_sub_left hu _))
 exact Nat.zero_le _
theorem naR7(a w r t z n:ℕ)(hb:b≤c)(hu:u≤d):
  occupancy a w c d r t z n≤occupancy a w b u r t z n:=
 sum_le_sum fun j _=>nkR4 a w
  (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) hb) _)
  (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) hu) _)
def nai8(b u:ℕ):=(occupancy 540 235 b u 0 0 0 540:ℚ)<8644116242878/46108
theorem nai8.mono(h:nai8 b u)(hb:b≤c)(hu:u≤d):nai8 c d:=
 lt_of_le_of_lt (Nat.cast_le.mpr (naR7 _ _ _ _ _ _ hb hu)) h
theorem nai8.checked(hb:0<b)(hu:0<u)
  (h:nae3 540 235 b u 0 0 0≤187475410):nai8 b u:=by
 rw[nal6 hb hu] at h
 exact lt_of_le_of_lt (Nat.cast_le.mpr h) (by norm_num)
theorem nai8.failed(hb:0<b)(hu:0<u)
  (h:187475410<nae3 540 235 b u 0 0 0):¬ nai8 b u:=by
 rw[nal6 hb hu] at h
 have hh:187475411≤occupancy 540 235 b u 0 0 0 540:=h
 exact not_lt.mpr (le_trans (by norm_num) (Nat.cast_le.mpr hh))
/-- Inclusive ranges for the exceptional active factors. -/
theorem nai8.small(h:¬ nai8 b u)(hu:3≤u)(hw:u≤3*b):
  b≤130∧u≤37:=by
 constructor
 · by_contra! hb
   exact h ((checked (b:=131) (u:=3) Dp Dp Kq).mono hb hu)
 · by_contra! hx
   exact h ((checked (b:=13) (u:=38) Dp Dp Kq).mono (by omega) hx)
/-- The least ordinary degree of an active factor that can be paid by the pocket. -/
theorem nai8.large(h:nai8 b u)(hw:u≤3*b):13≤b:=by
 by_contra! hb
 exact failed (b:=12) (u:=36) Dp Dp Kq (h.mono (by omega) (by omega))
theorem nai8.out(h:nai8 b u)(hc:0<c)(hd:0<d)
  (hv:187475410<nae3 540 235 c d 0 0 0):c<b∨d<u:=by
 by_contra! ha
 exact failed hc hd hv (h.mono ha.1 ha.2)
/-- The lower affine envelope of the active auxiliary region. -/
theorem nai8.line(h:nai8 b u)(hu:3≤u)(hw:u≤3*b):
  4939≤35*b+118*u:=by
 have hb:=h.large hw
 have h3:=h.out (c:=130) (d:=3) Dp Dp Kq
 have h5:=h.out (c:=127) (d:=5) Dp Dp Kq
 have h9:=h.out (c:=120) (d:=9) Dp Dp Kq
 have h16:=h.out (c:=107) (d:=16) Dp Dp Kq
 have h25:=h.out (c:=83) (d:=25) Dp Dp Kq
 have h32:=h.out (c:=53) (d:=32) Dp Dp Kq
 have h35:=h.out (c:=29) (d:=35) Dp Dp Kq
 have h36:=h.out (c:=19) (d:=36) Dp Dp Kq
 have h37:=h.out (c:=16) (d:=37) Dp Dp Kq
 omega
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J ι : Type} [Field E]
  {H D : MvPolynomial Coord E} {V : Submodule E (MvPolynomial Coord E)}
  {a w z r t j n : ℕ} {T : Finset J} {y : J → Coord → E}

theorem Stage.prior19 (h : Stage T y a w j V)
    (hp : Prior D T y a w r t z) :
    finrank E V ≤ debit a w ((j-z)*r) ((j-z)*t) := by
  have hn := pow_ne_zero (j-z) hp.ne
  have he : ∀ p ∈ V,D^(j-z) ∣ p :=
    fun p hh => hp.divides (h.cap hh) (h.contact p hh)
  rw [←extract_eq hn he]
  refine Envelope.rank (Envelope.of_extraction h.cap hn ?_ ?_)
  · rw [pow_degree hp.ne]
    exact Nat.mul_le_mul_left _ hp.degree
  rw [idx_pow hp.ne]
  exact Nat.mul_le_mul_left _ hp.index

theorem Supply.prior19 {P : ℕ → MvPolynomial Coord E → Prop} {σ : ℚ}
    (s : Supply T y a w n P σ) (hp : Prior D T y a w r t z) :
    σ ≤ ((z*debit a w 0 0 + occupancy a w r t 0 0 0 n : ℕ):ℚ) := by
  let f := fun i : ℕ => debit a w ((i+1-z)*r) ((i+1-z)*t)
  refine s.lower.trans (Nat.cast_le.mpr (le_trans
    (show (∑ i ∈ range n, finrank E (s.spaces i)) ≤ ∑ i ∈ range n,f i from
      sum_le_sum fun i hi => (s.proper i (mem_range.mp hi)).prior19 hp) ?_))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ z+n by omega))
    (f:=f) (fun i _ _ => Nat.zero_le _)) ?_
  rw [sum_range_add]
  apply add_le_add
  · have eq : ∑ i ∈ range z, f i = ∑ _i ∈ range z,debit a w 0 0 := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [f,show i+1-z=0 by omega,zero_mul]
    rw [eq,sum_const,card_range,smul_eq_mul]
  unfold occupancy
  apply sum_le_sum
  intro i _
  simp only [f,roomAt,show z+i+1-z=i+1 by omega,mul_zero,zero_add,le_refl]

theorem Prior.nv7G {s : Finset ι} {F : ι → MvPolynomial Coord E} {b u : ι → ℕ}
    (hp : ∀ i ∈ s, Prior (F i) T y a w (b i) (u i) z)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsRelPrime (F i) (F j)) :
    Prior (∏ i ∈ s, F i) T y a w (∑ i ∈ s, b i) (∑ i ∈ s, u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,sum_empty]
    exact none .. 
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    have hs : s ⊆ insert i s := subset_insert _ _
    apply (hp i (mem_insert_self ..)).two
      (ih (fun j hj => hp j (hs hj)) (fun j hj k hk => hc j (hs hj) k (hs hk)))
    exact IsRelPrime.prod_right fun j hj =>
      hc i (mem_insert_self ..) j (hs hj) (fun h => hi (h.symm ▸ hj))

theorem nc6B : debit 144500 63000 0 0 = 803242424113670751 := by
  have hh := debitI_eq 144500 63000 0 0
  have hh' : amt (debitI 144500 63000 0 0) = 864*803242424113670751 := by decide +kernel
  omega

def nb6t (r t z : ℕ) : Prop :=
  nag5 < z*803242424113670751+nae3 144500 63000 r t 0 0 0

instance : Decidable (nb6t r t z) := by unfold nb6t;infer_instance

theorem MidSetup.capacity19 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t z)
    (hr : 0 < r) (ht : 0 < t) : nb6t r t z := by
  have hs := g.supply.prior19 hp
  rw [nc6B] at hs
  rw [nb6t,nal6 hr ht]
  exact Nat.cast_lt.mp (na5z.trans_le hs)

/-- An inadmissible corner excludes all larger products. -/
theorem MidSetup.corner19 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t z)
    {a w : ℕ} (ha : 0 < a) (hw : 0 < w) (he : ¬ nb6t a w z) :
    r < a ∨ t < w := by
  by_contra! h
  exact he (g.capacity19 (hp.narrow le_rfl le_rfl h.1 h.2 le_rfl) ha hw)

theorem MidSetup.cap19 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t z)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) {a w : ℕ} (ha : 0 < a) (hw : 0 < w)
    (he : ¬ nb6t a 3 z) (hf : ¬ nb6t ((w+2)/3) w z) :
    r < a ∧ t < w := by
  have h₁ := g.corner19 hp ha (by decide) he
  have h₂ := g.corner19 hp (by omega) hw hf
  omega

theorem MidSetup.cap297 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t 297)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 108 ∧ t ≤ 30 :=
  by have hh := g.cap19 hp hr ht (a:=109) (w:=31) (by decide) (by decide)
       (by decide +kernel) (by decide +kernel)
     omega

theorem MidSetup.cap300 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t 300)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 109 ∧ t ≤ 31 :=
  by have hh := g.cap19 hp hr ht (a:=110) (w:=32) (by decide) (by decide)
       (by decide +kernel) (by decide +kernel)
     omega

theorem MidSetup.cap250 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t 250)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 99 ∧ t ≤ 28 :=
  by have hh := g.cap19 hp hr ht (a:=100) (w:=29) (by decide) (by decide)
       (by decide +kernel) (by decide +kernel)
     omega

theorem MidSetup.cap400 {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : Prior D fam.labels y₀ 144500 63000 r t 400)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 136 ∧ t ≤ 38 :=
  by have hh := g.cap19 hp hr ht (a:=137) (w:=39) (by decide) (by decide)
       (by decide +kernel) (by decide +kernel)
     omega

end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol Raw Layers Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {F G H:Form k}{b u z m:ℕ}
 {fam:Family}{y:K→ Coord→E}{S:Finset (Form k)}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- Paying more than the threshold forces this component in interpolation rows. -/
def Rich19(fam:Family)(y:K→ Coord→E)(z:ℕ)(H:Form k):Prop:=
 3∈(toE H).vars∧H.totalDegree≤251 ∧
  unit19*ncH2 H.totalDegree (Raw.index H) z<(hits fam y H).card
theorem Rich19.full(h:Rich19 fam y z H)(a:Atom F H):
  Full fam y (toE H) H.totalDegree (Raw.index H) (hits fam y H):=
 ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt h.2.2),
  fun _ hx=>(mem_filter.mp hx).2⟩,h.1,h.2.1⟩
theorem Rich19.prior(h:Rich19 fam y z H)(g:MidConcrete k fam y)(a:Atom F H)
  (hp:PolyBox k m (toE H))(hm:m≤1100000000):
  Prior (toE H) fam.labels y 144500 63000 H.totalDegree (Raw.index H) z:=
 (h.full a).no0c g hp hm h.2.2
theorem Rich19.group(g:MidConcrete k fam y)
  (hr:∀H∈S,Rich19 fam y z H)(ha:∀H∈S,Atom F H)
  (hp:∀H∈S,PolyBox k m (toE H))(hm:m≤1100000000)
  (hd:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)):
  Prior (toE (∏H∈S,H)) fam.labels y 144500 63000
   (∑H∈S,H.totalDegree) (∑H∈S,Raw.index H) z:=by
 rw[map_prod]
 exact Prior.nv7G (fun H hH=>(hr H hH).prior g (ha H hH) (hp H hH) hm) hd
theorem Rich19.limit(g:MidConcrete k fam y)
  (hr:∀H∈S,Rich19 fam y 297 H)(ha:∀H∈S,Atom F H)
  (hp:∀H∈S,PolyBox k m (toE H))(hm:m≤1100000000)
  (hd:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)):
  (∑H∈S,H.totalDegree)≤108∧(∑H∈S,Raw.index H)≤30:=by
 rcases S.eq_empty_or_nonempty with h|⟨H,hH⟩
 · simp[h]
 apply g.toMidSetup.cap297 (Rich19.group g hr ha hp hm hd)
 · rw[mul_sum]
   exact sum_le_sum fun G _=>index_le_degree G
 exact((hr H hH).full (ha H hH)).low.trans (single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH)
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E][Infinite E]
 {H:Poly E}{b u n s v f R ε:ℕ}
 {T T₀:Finset J}{y:J→ Coord→E}{P:ℕ→ Poly E→ Prop}
/-- Exact one-prime arithmetic. Here n is the actual label count. -/
def solo19(b u n s v f R ε:ℕ):Prop:=
 let A:=nae3 144500 63000 b u 0 0 0
 A≤nag5∧na92 b u b u n s v f R (nag5-A) ε
instance:Decidable (solo19 b u n s v f R ε):=by
 unfold solo19;dsimp only;infer_instance
theorem solo19.count(hc:solo19 b u n s v f R ε)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hH:TypeCap H b u)(hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hT:T⊆T₀)(hv:∀x∈T,eval (y x) H=0)
  (hchart:na1a H T y s v f R):T.card<n:=by
 by_contra! hn
 have hb:0<H.totalDegree:=hH.degree.symm ▸ hH.degree_pos
 have hu:0< idx H:=by
  have hw:=hc.2.2.2.2.2.2.2.2.1
  by_contra! hz
  have hzero:u=0:=by have:=hH.index;omega
  rw[hzero] at hw
  simp[netM18] at hw
 apply hs.nl1Y (I:={H}) hT
 · simpa using hH.prime
 · simp
 · simpa using hd
 · simpa using ha
 · simpa using hb
 · simpa using hu
 · simpa using hv
 intro m _ he
 have hm:(n:ℚ)≤ m H:=
  (Nat.cast_le.mpr hn).trans_eq (by simpa using he.symm)
 unfold fits19
 simp only[prod_singleton,hH.degree,hH.index]
 let A:=nae3 144500 63000 b u 0 0 0
 refine⟨fun _=>nag5-A,?_,?_⟩
 · rw[sum_singleton]
   exact le_of_eq (Nat.add_sub_of_le hc.1)
 intro G hG
 obtain rfl:=mem_singleton.mp hG
 exact⟨n,s,v,f,R,ε,hm,by rw[hH.degree,hH.index];exact hc.2,hchart⟩
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {H:MvPolynomial Coord E}{b u n s ε:ℕ}
 {fam:Family}{T:Finset K}{y:K→ Coord→E}
/-- Natural vertical speed. The horizontal speed is recorded in twentieths
    and n counts blocks of one trillion labels. -/
def nba1(b u n s ε:ℕ):Prop:=
 33*vRate u≤ s∧40*(b-1)≤ s ∧
  solo19 b u (unit19*n) s (vRate u) (fee19 b u) 118023 ε
instance:Decidable (nba1 b u n s ε):=by unfold nba1;infer_instance
theorem nba1.count(hc:nba1 b u n s ε)
  (g:MidSetup fam y)(h:Full fam y H b u T)(ha:Accessible (Ideal.span {H}))
  (hchart:na1a H T y s (vRate u) (fee19 b u) 118023):
  T.card<unit19*n:=
 hc.2.2.count g.supply h.toTypeCap h.derivative ha h.inside h.vanishes hchart
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Layers
open Tests Contact.Mix.Profile
variable{b u s v f R:ℕ}{wide:Bool}
def topδ19(f:ℕ):=min 330
 ((250000*f-250000*21000000-75521*76061*64013)/(75521*76061*380))
def na2z(s v f R:ℕ)(wide:Bool):=
 R=354069 ∧
  ((wide=true∧s=5440∧v=117∧f=5821000000) ∨
   (wide=false∧s=7320∧v=185∧f=2370000000))
def na0i(b u s v f R:ℕ):=
 R=118023∧b≤316∧s=20*(s/20)∧40*(b-1)≤ s∧2*u≤v+5 ∧
  (na05 (s/20) v f 1 (topδ19 f) ∨
   na05 (s/20) v f 2 (topδ19 f) ∨
   na05 (s/20) v f 3 (topδ19 f))
def ncZ2(b u s v f R:ℕ):=
 R=118023∧40*(b-1)≤ s∧33*v≤ s∧2*u≤v+5 ∧
  (f=118023^2 ∨
   (b≤251∧f=7766500000∧(naY9 b u=true∨nae3 540 235 b u 0 0 0≤187475410)))
def naF7(b u s v f R:ℕ)(wide:Bool):=
 ncZ2 b u s v f R ∨
  (nae3 540 235 b u 0 0 0≤187475410 ∧
   (na2z s v f R wide∨na0i b u s v f R))
instance:Decidable (na2z s v f R wide):=by unfold na2z;infer_instance
instance:Decidable (na0i b u s v f R):=by unfold na0i;infer_instance
instance:Decidable (ncZ2 b u s v f R):=by unfold ncZ2;infer_instance
instance:Decidable (naF7 b u s v f R wide):=by unfold naF7;infer_instance
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset Tests
open scoped Classical
/-- An upper bound with fixed price t per unit of the singularity allowance.
Its bound on each order e is affine in the density d. -/
structure Chord19(h k c z d:ℚ) (N m:ℕ) (κ σ t:ℚ):Prop where
 pos:0<h
 fee:0<d
 bound:∃a:ℚ,Bound h k c z d N m a (d*t)∧a+κ*t<σ
variable{N m:ℕ}{h k c z d p q κ σ t:ℚ}
 {h₁ k₁ c₁ z₁ d₁ κ₁ σ₁ h₂ k₂ c₂ z₂ d₂ κ₂ σ₂:ℚ}
theorem Chord19.valid(h₀:Chord19 h k c z d N m κ σ t):Valid h k c z d N m 0 κ σ:=by
 obtain⟨a,hb,ha⟩:=h₀.bound
 intro J
 apply hb.valid h₀.fee
 rwa[zero_add,mul_left_comm κ d,mul_div_cancel_left₀ _ h₀.fee.ne']
theorem Chord19.mix(h₀:Chord19 h₁ k₁ c₁ z₁ d₁ N m κ₁ σ₁ t)
  (h₃:Chord19 h₂ k₂ c₂ z₂ d₂ N m κ₂ σ₂ t)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)(ec:c=p*c₁+q*c₂)
  (ez:z=p*z₁+q*z₂)(ed:d=p*d₁+q*d₂)
  (eκ:κ=p*κ₁+q*κ₂)(eσ:p*σ₁+q*σ₂≤σ):
  Chord19 h k c z d N m κ σ t:=by
 have pos (x y:ℚ) (hx:0<x) (hy:0<y):0<p*x+q*y:=by
  rcases hp.eq_or_lt with hp'|hp'
  · subst p
    rw[zero_add] at hs
    rw[hs,zero_mul,one_mul,zero_add]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hx) (mul_nonneg hq hy.le)
 have hh:=eh.symm ▸ pos _ _ h₀.pos h₃.pos
 have hd:=ed.symm ▸ pos _ _ h₀.fee h₃.fee
 obtain⟨a,ha,ha'⟩:=h₀.bound
 obtain⟨b,hb,hb'⟩:=h₃.bound
 refine⟨hh,hd,p*a+q*b,⟨?_,?_⟩,?_⟩
 · exact mul_nonneg hd.le (nonneg_of_mul_nonneg_right ha.1 h₀.fee)
 · intro e he hm
   have hc:bill h k c z d N e ≤
     p*bill h₁ k₁ c₁ z₁ d₁ N e+q*bill h₂ k₂ c₂ z₂ d₂ N e:=by
    unfold bill row cell
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _=> ?_
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _=>scaled_chord hp hq hh h₀.pos h₃.pos eh ?_
    rw[ez,ek,ec,ed]
    ring
   exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha.2 e he hm) hp)
    (mul_le_mul_of_nonneg_left (hb.2 e he hm) hq)).trans_eq (by rw[ed];ring))
 · have h₁':=sub_pos.mpr ha'
   have h₂':=sub_pos.mpr hb'
   rw[eκ]
   linarith only[pos _ _ h₁' h₂',eσ]
theorem Chord19.segment(h₀:Chord19 h k c z d₁ N m κ σ₁ t)
  (h₁:Chord19 h k c z d₂ N m κ σ₂ t)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (ed:d=p*d₁+q*d₂)(eσ:p*σ₁+q*σ₂≤σ):
  Chord19 h k c z d N m κ σ t:=by
 have aux (a:ℚ):a=p*a+q*a:=by rw[←add_mul,hs,one_mul]
 exact h₀.mix h₁ hp hq hs (aux _) (aux _) (aux _) (aux _) ed (aux _) eσ
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers
variable{h k c z d f n N m μ t:ℕ}
def base19(h k c z d f n:ℕ):=centerI h z (k+c) f (c*f+d) n
def naY8(h k c z d f n μ t:ℕ):Prop:=
 let b:=base19 h k c z d f n
 0<h∧0<k∧0<d∧0<f∧b+2+k*t≤μ ∧
  premiumOK b (premI h z (k+c) n) (d*t/f) (c*f+d) d
instance:Decidable (naY8 h k c z d f n μ t):=by
 unfold naY8;dsimp only;infer_instance
theorem naY8.sound(h₀:naY8 h k c z d f n μ t)(m:ℕ):
  Chord19 h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hd,hf,ha,hp⟩:=h₀
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 have hq:=centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m
 have ht':(↑(d*t/f:ℕ):ℚ)≤((d:ℚ)/f)*t:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℚ)<f)]
  exact_mod_cast (Nat.div_mul_le_self (d*t) f)
 refine⟨Nat.cast_pos.mpr hh,hr,basic h z ((k:ℚ)+c) ((c:ℚ)+d/f) n,⟨hq.1.trans ht',?_⟩,?_⟩
 · intro e he hm
   have hp:(1:ℚ)≤e:=by exact_mod_cast he
   exact(hq.2 e he hm).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht'
    (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))))
 · unfold base19 at ha
   have hq:(↑(centerI h z (k+c) f (c*f+d) n):ℚ)+2+k*t≤μ:=by exact_mod_cast ha
   linarith only[hq,hb.2]
/-- The same integer t for both endpoints makes all multiplicity penalties
affine in the effective number of labels. -/
structure nab6 where
 s:ℕ
 v:ℕ
 f:ℕ
 rate:ℕ
 eps:ℕ
 slope:ℕ
 left:ℕ
 right:ℕ
namespace nab6
variable{p:nab6}{b u β ι r w lo hi:ℕ}{wide:Bool}
def ok(p:nab6)(wide:Bool)(b u β ι r w lo hi:ℕ):Prop:=
 let k:=netM18 p.v b u p.s β ι
 let y:=netM18 p.v b u p.s 144503 63003
 let h:=netH18 p.v b u p.s
 let c:=netM18 p.v b u p.s r w
 let j:=144500/(r+β)+1
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 naF7 b u p.s p.v p.f p.rate wide ∧
 0<lo∧0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(hi+1))+3*k*p.f) (12*(720*(hi+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  naY8 h k c (y+p.eps) (720*lo) p.f j p.left p.slope ∧
  naY8 h k c (y+p.eps) (720*hi) p.f j p.right p.slope
instance:Decidable (p.ok wide b u β ι r w lo hi):=by
 unfold ok;dsimp only;infer_instance
theorem ticket(hp:p.ok wide b u β ι r w lo hi):
  naF7 b u p.s p.v p.f p.rate wide:=hp.1
theorem linear(hp:p.ok wide b u β ι r w lo hi)
  {x y:ℚ}(hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (hn:(n:ℚ)=x*lo+y*hi):
  let k:=netM18 p.v b u p.s β ι
  let z:=netM18 p.v b u p.s 144503 63003+p.eps
  let h:=netH18 p.v b u p.s
  let c:=netM18 p.v b u p.s r w
  Chord19 h k c z (density p.f n) (144500/(r+β)+1) β k
   (x*p.left+y*p.right) p.slope:=by
 obtain⟨_,_,_,_,_,_,_,_,h₀,h₁⟩:=hp
 dsimp only
 refine(h₀.sound β).segment (h₁.sound β) hx hy hs ?_ le_rfl
 unfold density
 push_cast
 rw[hn]
 ring
end nab6
end Aster71.Tests
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests.nab6
open Layers
variable{b u β ι r w lo hi n l:ℕ}{p:nab6}{wide:Bool}
theorem sound{B:Box (Fin 4)}(h:p.ok wide b u β ι r w lo hi)
  (hg:Measure18 p.v B b u l p.s)
  {x y:ℚ}(hx:0≤x)(hy:0≤y)(hs₀:x+y=1)
  (hl:lo≤n)(hu:n≤hi)(hn₀:(n:ℚ)=x*lo+y*hi):
  0<n∧0<(p.f:ℚ)∧0<(p.rate:ℚ)∧0<strength B l b u ∧
  JointMargin19 B b u l 144500 63000 (n+1) p.f p.rate (charge B l b u β ι) p.eps ∧
  Valid (strength B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+p.eps)
   (density p.f n) (144500/(r+β)+1) β 0 (charge B l b u β ι)
   (x*p.left+y*p.right):=by
 have h₀:=linear h hx hy hs₀ hn₀
 obtain⟨_,hn,hv,hs,hf,hr,he,hm,_,_⟩:=h
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(a:ℚ)/q:=by positivity
 refine⟨hn.trans_le hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←naX1 hs]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr he,(a:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (na2G hf hq hm)
   have ht:density p.f (n+1)≤density p.f (hi+1):=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_succ hu)) (by positivity)
   exact min_le_min (add_le_add ht le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl)
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,←naX1 hs,←nag6 hs,←nag6 hs,
  ←nag6 hs]
 dsimp only at h₀
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀.valid
end Aster71.Tests.nab6
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:nab6}
def usable19(H:Poly E)(T:Finset J)(y:J→ Coord→E)(wide:Bool):Prop:=
 ∀s v f R:ℕ,naF7 H.totalDegree (idx H) s v f R wide→na1a H T y s v f R
/-- A numerical invoice for one of the projections. The graph ticket is
the only part that has to be realized on a particular field of jets. -/
def nbb1(wide:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(p:nab6) (lo hi n:ℕ) (x z:ℚ),p.ok wide b u β ι r w lo hi ∧
  0≤x∧0≤z∧x+z=1∧lo≤n∧n≤hi∧(n:ℚ)=x*lo+z*hi ∧
  (n:ℚ)≤ m∧x*p.left+z*p.right≤μ
theorem nbb1.project[Infinite E]
  (h:nbb1 wide H.totalDegree (idx H) F.totalDegree (idx F)
   D.totalDegree (idx D) (nai0 S e k) μ)
  (hc:usable19 H T y wide)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H (fun j=>extract (D^(j+1)) (hs.spaces j)) 144500 144500≤μ:=by
 obtain⟨p,lo,hi,n,x,z,ho,hx,hz',hadd,hl,hu,hn₀,hn,hμ⟩:=h
 obtain⟨ℓ,B,hg,hc'⟩:=hc _ _ _ _ (nab6.ticket ho)
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=nab6.sound ho hg hx hz' hadd hl hu hn₀
 obtain⟨U,hU,hlo,hhi⟩:=nai0.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (nai0.le_card (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc' U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.vanishes.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.contact)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:JointTested19 B H F H.totalDegree (idx H) ℓ U y e k p.f p.rate:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact(ht.prepayment hs le_rfl ((hU.trans hS).trans hT) hD
  (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv).le.trans hμ
theorem nbb1.plain[Infinite E]
  (h:nbb1 wide H.totalDegree (idx H) F.totalDegree (idx F)
   0 0 (nai0 S e k) μ)
  (hc:usable19 H T y wide)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)(hb:0<F.totalDegree)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H hs.spaces 144500 144500≤μ:=by
 have h₁:idx (1:Poly E)=0:=
  Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
 have hx:nbb1 wide H.totalDegree (idx H) F.totalDegree (idx F)
   (1:Poly E).totalDegree (idx (1:Poly E)) (nai0 S e k) μ:=by
  rwa[h₁,totalDegree_one]
 have hp':=hx.project hc hs hT hS hF one_ne_zero hp hb (fun _ _=>by simp) hd ha hk he
 simpa only[one_pow,extract_one] using hp'
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
variable{wide:Bool}
def nen3(wide:Bool)(I:Finset (Poly E))(m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℚ,
  (nae3 144500 63000 F.totalDegree (idx F) 0 0 0:ℚ) + ∑H∈I,μ H≤nag5 ∧
  ∀H∈I,nbb1 wide H.totalDegree (idx H) F.totalDegree (idx F) 0 0 (m H) (μ H)
theorem Supply.nfh9[Infinite E]
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hu:U⊆T)(hI:ActiveSet19 I)
  (ha:∀H∈I,usable19 H T y wide)
  (hv:∀x∈U,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,Shared19 I U y m→nen3 wide I m):False:=by
 let F:= ∏H∈I,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 obtain⟨k,e,V,hm,hk,he⟩:=hI.orders hv
 obtain⟨μ,hpay,hμ⟩:=pay _ hm
 have each (H) (hH:H∈I):naz7 F H hs.spaces 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=he H hH
  exact(hμ H hH).plain (ha H hH) hs hT (hsub.trans hu) hF (hI.prime H hH)
   hI.degree (na2A hI.prime hI.pair hI.motion hH) (hI.chart H hH)
   (fun x hx=>hk x (hsub hx)) hord
 have hr:=hs.nbM6 h₁ hI.pair hI.degree
 rw[nal6 hI.degree hI.index] at hpay
 exact na5z.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum each)).trans hpay))
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
section
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:nab6}
def nag3(wide:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(n s v f R:ℕ) (ε:ℚ),
  (n:ℚ)≤ m∧naF7 b u s v f R wide ∧
  ∀(B:Box Coord) (l:ℕ),Measure18 v B b u l s →
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<strength B l b u ∧
  JointMargin19 B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  Valid (strength B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+ε)
   (density f n) (144500/(r+β)+1) β 0 (charge B l b u β ι) μ
theorem nag3.project[Infinite E]
  (h:nag3 wide H.totalDegree (idx H) F.totalDegree (idx F)
   D.totalDegree (idx D) (nai0 S e k) μ)
  (hc:usable19 H T y wide)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H (fun j=>extract (D^(j+1)) (hs.spaces j)) 144500 144500≤μ:=by
 obtain⟨n,s,v,f,R,ε,hn,htick,ready⟩:=h
 obtain⟨ℓ,B,hg,hc'⟩:=hc _ _ _ _ htick
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=ready B ℓ hg
 obtain⟨U,hU,hlo,hhi⟩:=nai0.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (nai0.le_card (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc' U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.vanishes.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.contact)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:JointTested19 B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact(ht.prepayment hs le_rfl ((hU.trans hS).trans hT) hD
  (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv).le
theorem nag3.plain[Infinite E]
  (h:nag3 wide H.totalDegree (idx H) F.totalDegree (idx F)
   0 0 (nai0 S e k) μ)
  (hc:usable19 H T y wide)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)(hb:0<F.totalDegree)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H hs.spaces 144500 144500≤μ:=by
 have h₁:idx (1:Poly E)=0:=
  Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
 have hx:nag3 wide H.totalDegree (idx H) F.totalDegree (idx F)
   (1:Poly E).totalDegree (idx (1:Poly E)) (nai0 S e k) μ:=by
  rwa[h₁,totalDegree_one]
 have hp':=hx.project hc hs hT hS hF one_ne_zero hp hb (fun _ _=>by simp) hd ha hk he
 simpa only[one_pow,extract_one] using hp'
end
section
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
variable{wide:Bool}
def na5U(wide:Bool)(I:Finset (Poly E))(m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℚ,
  (nae3 144500 63000 F.totalDegree (idx F) 0 0 0:ℚ) + ∑H∈I,μ H≤nag5 ∧
  ∀H∈I,nag3 wide H.totalDegree (idx H) F.totalDegree (idx F) 0 0 (m H) (μ H)
theorem Supply.charge19[Infinite E]
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hu:U⊆T)(hI:ActiveSet19 I)
  (ha:∀H∈I,usable19 H T y wide)
  (hv:∀x∈U,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,Shared19 I U y m→na5U wide I m):False:=by
 let F:= ∏H∈I,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 obtain⟨k,e,V,hm,hk,he⟩:=hI.orders hv
 obtain⟨μ,hpay,hμ⟩:=pay _ hm
 have each (H) (hH:H∈I):naz7 F H hs.spaces 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=he H hH
  exact(hμ H hH).plain (ha H hH) hs hT (hsub.trans hu) hF (hI.prime H hH)
   hI.degree (na2A hI.prime hI.pair hI.motion hH) (hI.chart H hH)
   (fun x hx=>hk x (hsub hx)) hord
 have hr:=hs.nbM6 h₁ hI.pair hI.degree
 rw[nal6 hI.degree hI.index] at hpay
 exact na5z.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum each)).trans hpay))
def nen4(wide:Bool)(L I:Finset (Poly E))
  (p m:Poly E→ℚ):Prop:=
 let D:= ∏H∈L,H
 let F:= ∏H∈I,H
 ∃μ ν:Poly E→ℚ,
  (nae3 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0:ℚ) +
    (∑H∈I,ν H) + ∑H∈L,μ H≤nag5 ∧
  (∀H∈L,nag3 wide H.totalDegree (idx H) D.totalDegree (idx D) 0 0 (p H) (μ H)) ∧
  (∀H∈I,nag3 wide H.totalDegree (idx H) F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
theorem Supply.nhw8[Infinite E]
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hu:U⊆T)(ht:S⊆T)
  (hL:ActiveSet19 L)(hI:ActiveSet19 I)
  (ha:∀H∈I,usable19 H T y wide)(hc:∀H∈L,usable19 H T y wide)
  (hU:∀x∈U,eval (y x) (∏H∈L,H)=0)
  (hS:∀x∈S,eval (y x) (∏H∈I,H)=0)
  (hd:∀x∈S,eval (y x) (∏H∈L,H)≠0)
  (pay:∀p m:Poly E→ℚ,Shared19 L U y p→ Shared19 I S y m →
   nen4 wide L I p m):False:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have h₂:∀H∈L,H≠0:=fun H hH=>(hL.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr h₂
 obtain⟨kl,el,Sl,hl,hkl,hel⟩:=hL.orders hU
 obtain⟨ki,ei,Si,hi,hki,hei⟩:=hI.orders hS
 obtain⟨μ,ν,hpay,hμ,hν⟩:=pay _ _ hl hi
 have eachL (H) (hH:H∈L):naz7 D H hs.spaces 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=hel H hH
  exact(hμ H hH).plain (hc H hH) hs hT (hsub.trans hu) hD (hL.prime H hH) hL.degree
   (na2A hL.prime hL.pair hL.motion hH) (hL.chart H hH)
   (fun x hx=>hkl x (hsub hx)) hord
 have eachI (H) (hH:H∈I):naz7 F H
   (fun j=>extract (D^(j+1)) (hs.spaces j)) 144500 144500≤ν H:=by
  obtain⟨hsub,hord⟩:=hei H hH
  exact(hν H hH).project (ha H hH) hs hT (hsub.trans ht) hF hD (hI.prime H hH) hI.degree
   (fun x hx=>hd x (hsub hx))
   (na2A hI.prime hI.pair hI.motion hH) (hI.chart H hH)
   (fun x hx=>hki x (hsub hx)) hord
 have hr:=hs.neY4 h₁ hI.pair hI.degree h₂ hL.pair hL.degree
 rw[nal6 hI.degree hI.index] at hpay
 exact na5z.not_ge (hr.trans ((add_le_add (add_le_add le_rfl
  (sum_le_sum eachI)) (sum_le_sum eachL)).trans hpay))
end
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:nab6}
def naL4(b u s v f R:ℕ)(wide see:Bool):Prop:=
 naF7 b u s v f R wide∨(see=true∧na0i b u s v f R)
instance (s v f R:ℕ) (see:Bool):Decidable (naL4 b u s v f R wide see):=by
 unfold naL4;infer_instance
def nav1(wide see:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(n s v f R:ℕ) (ε:ℚ),
  (n:ℚ)≤ m∧naL4 b u s v f R wide see ∧
  ∀(B:Box Coord) (l:ℕ),Measure18 v B b u l s →
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<strength B l b u ∧
  JointMargin19 B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  Valid (strength B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+ε)
   (density f n) (144500/(r+β)+1) β 0 (charge B l b u β ι) μ
theorem nag3.witness(h:nag3 wide b u β ι r w m μ)(see:Bool):
  nav1 wide see b u β ι r w m μ:=by
 obtain⟨n,s,v,f,R,ε,hn,ht,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn,.inl ht,hp⟩
end Aster71.Layers
end
end
end
section
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L H:Poly E}{e:K→ℕ}{α:ℚ}{T₀:Finset K}
local notation "ν" => algebraMap (Polynomial k) E
open Census Koala73.Loom
theorem Census.TypeCap.nbK1(h:TypeCap H b₀ w₀):
  Law H 3 b₀ w₀:=
 ⟨h.degree.le,cap_equiv.mp h.index.le,fun i _=>by omega⟩
theorem Speeds.nB6H(he:Speeds B₀ l s v₀)(hl:3≤l):B₀.Standard:=
 ⟨he.first,he.second,
  hl.trans ((Nat.le_mul_of_pos_right l he.ordinary).trans he.horizontal),
  hl.trans ((Nat.le_mul_of_pos_right l he.index).trans he.vertical)⟩
theorem Census.TypeCap.nbK0(h:TypeCap H b₀ w₀)
  (hi:pderiv 3 H≠0):3∈H.vars:=by
 by_contra h
 exact hi (pderiv_eq_zero_of_notMem_vars h)
/-- Complete a scene from its fixed surface estimate. No condition of the
form 20 ∣ S is needed to use the velocity s = S/20. -/
theorem JetData.ncY9
  {x:E}(hjet:JetData f ι x d j₀ T₀ 3 n)(he:Speeds B₀ l s v₀)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hl₀:3≤l)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)(hb:b₀<2130706433)
  (hs:2*(b₀-1)≤ s)(hv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈thick (j₀ z) (e z))(hw:0 < ∑z∈T,e z)
  (ha:0≤α)
  (hfix:RateCap (B₀.chart E) (Ideal.span {H}) T j₀ (fun _=>1) 2 α):
  B₀.Scene H T j₀ e α ((118023:ℚ)/l):=by
 have hc:r.c+1≤118023:=by have:=hr.tight;omega
 refine⟨hH.prime,he.nB6H hl₀,ho,hw,hfix,?_,ha,by positivity⟩
 exact((hjet.sub hsub (le_refl 3)).mid_curve hH.nbK1 (hH.nbK0 hi)
  hb he hs hv hr hn hl).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
/-- Direct surface estimate when the chart covers the initial motion. -/
theorem JetData.nBq6
  {x:E}(hjet:JetData f ι x d j₀ T₀ 3 n)(he:Speeds B₀ l s v₀)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hl₀:3≤l)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)(hb:b₀<2130706433)
  (hs:2*(b₀-1)≤ s)(hv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈thick (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.Scene H T j₀ e ((118023:ℚ)^2/(l:ℚ)^2) ((118023:ℚ)/l):=by
 refine hjet.ncY9 he hr hn hl hl₀ hH hi hb hs hv hsub ho hw (by positivity) ?_
 have hcur:RateCap (B₀.chart E) (Ideal.span {H}) T j₀ (fun _=>1) 1
   (↑(r.c+1:ℕ)/(l:ℚ)):=by
  simpa using (hjet.sub hsub (le_refl 3)).mid_curve hH.nbK1 (hH.nbK0 hi)
   hb he hs hv hr hn hl
 refine(hcur.surface (by omega) he.pos).mono ?_
 have hc:(r.c:ℚ)+2≤118023:=by
  exact_mod_cast (show r.c+2≤118023 by have:=hr.tight;omega)
 rw[Nat.cast_add,Nat.cast_one,pow_two,pow_two,div_mul_div_comm]
 exact div_le_div_of_nonneg_right
  (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
/-- The graph construction may be invoked on any incident subset of the
original sample and in any chart satisfying the speed and cost conditions. -/
def Pole.Cluster.Available(k:Type)[Field k][Algebra (Polynomial k) E]
  (T:Finset K)(j:K→ Coord→E)(d:Derivation ℤ E E)(r:MidRate):Prop:=
 ∀{S:Finset K} {G:Ideal (Poly E)},S⊆T→G.IsPrime→dim G=2 →
  (∀z∈S,j z∈zeroLocus E G) →
  (∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V)→ Pole.Cluster.Rules k G S j d r
end Aster71
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Koala73.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:MidRate}{f:ℕ}
open Aster71.Contact.Mix.Profile
/-- The last fallback uses the regular graph's own numerator relation. -/
theorem last_fallback(rules:Rules k₀ G T j₀ d p)
  (sep:Separate k₀ G 97 51)(hs:Speeds B l s v)
  (hf:na5C s v f 192 97 3840504244):Bound B G T j₀ l f:=by
 obtain⟨D,hd,ha,hb⟩:=exact_box (s:=192) (v:=97) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold Affordable;decide+kernel:Affordable 3840504244 269)
   sep (by unfold Fits;decide)
 exact Bound.scale (h (Offer.driver hd.speeds Dp Dp)) rules.dimension
  hs hd.speeds ha hb hf
theorem first_fallback(rules:Rules k₀ G T j₀ d p)
  (batch:Harvest k₀ G T j₀ d)
  (hs:Speeds B l s v)(hf:500*97≤1*s*δ)(hw:500*50≤1*v*δ)
  (hcase:(500*(s/2+1)≤ s*δ∧500*((v+1)/2+3)≤v*δ) ∨
   na5C s v f 192 97 3840504244)
  (pay:PayWith B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases hcase with ⟨h₁,h₂⟩|hscale
 · exact pay (Offer.driver hs h₁ h₂)
 rcases batch.one with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 exact last_fallback rules hdead hs hscale
theorem second_fallback(rules:Rules k₀ G T j₀ d p)
  (batch:Harvest k₀ G T j₀ d)
  (hs:Speeds B l s v)(hf:500*141≤2*s*δ)(hw:500*74≤2*v*δ)
  (hscale:na5C s v f 282 151 2993578986)
  (pay:PayWith B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases batch.two with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 obtain⟨D,hd,ha,hb⟩:=exact_box (s:=282) (v:=151) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold Affordable;decide+kernel:Affordable 2993578986 172)
   hdead (by unfold Fits;decide)
 refine Bound.scale (first_fallback rules batch hd.speeds Dp Dp ?_ h)
  rules.dimension hs hd.speeds ha hb hscale
 exact Or.inr (by unfold na5C;decide+kernel)
theorem third_fallback(rules:Rules k₀ G T j₀ d p)
  (batch:Harvest k₀ G T j₀ d)
  (hs:Speeds B l s v)(hf:500*184≤3*s*δ)(hw:500*94≤3*v*δ)
  (hscale:na5C s v f 366 185 2364933434)
  (pay:PayWith B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases batch.three with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 obtain⟨D,hd,ha,hb⟩:=exact_box (s:=366) (v:=185) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold Affordable;decide+kernel:Affordable 2364933434 100)
   hdead (by unfold Fits;decide)
 refine Bound.scale (second_fallback rules batch hd.speeds Dp Dp ?_ h)
  rules.dimension hs hd.speeds ha hb hscale
 unfold na5C
 decide+kernel
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Koala73.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:MidRate}{f:ℕ}
open Aster71.Contact.Mix.Profile
/-- Direct graph pricing with automatic changes of chart for each possible
loss of the W variable.  The initial case is allowed to use a driver
which is independent of the displayed separating equation. -/
theorem Rules.pay(rules:Rules k₀ G T j₀ d p)(batch:Harvest k₀ G T j₀ d)
  (rate:na05 s v f r δ)(hs:Speeds B l s v)
  (pay:PayWith B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 obtain⟨_,_,_,_,_,_,_,_,hcase⟩:=rate
 rcases hcase with ⟨rfl,_,hn,hw,hcase⟩|⟨rfl,hn,hw,hscale⟩|⟨rfl,hn,hw,hscale⟩
 · exact first_fallback rules batch hs hn hw hcase pay
 · exact second_fallback rules batch hs hn hw hscale pay
 exact third_fallback rules batch hs hn hw hscale pay
theorem Rules.self(rules:Rules k₀ G T j₀ d p)(batch:Harvest k₀ G T j₀ d)
  (rate:na05 s v f r δ)(hs:Speeds B l s v)(hl:l≤22000)
  (h3:3∣l)(hsep:Separate k₀ G n w)(hfit:Fits n w s v):
  Bound B G T j₀ l f:=by
 apply rules.pay batch rate hs
 obtain⟨h₁,h₂,h₃,h₄,_,_,hplain,hcharge,_⟩:=rate
 exact rules.law ⟨hs,hl,h3,by omega,h₂,h₄,h₃⟩ ⟨hplain,hcharge⟩ hsep hfit
end Aster71.Pole.Cluster
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
open Blossom Pole.Cluster
variable{H:Poly E}{m N:ℕ}{c:ℚ}
open Contact.Mix.Profile
open Koala73.Loom Contact Integral19 Census Layers
variable{P:Polynomial (Poly E)}{T₀:Finset K}{q:ℕ}{e:K→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) ν
private theorem nBq5(l:ℕ)(hc:r.c+1≤118093)(hg:118093*18002≤g):
  ((r.c+1:ℚ)/l)*((18000:ℕ)/(l:ℚ))+((r.c+1:ℚ)/l)*(2/l)≤(g:ℚ)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤118093:=by exact_mod_cast hc
 have hh':(118093:ℚ)*18002≤g:=by exact_mod_cast hg
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,←add_div]
 exact div_le_div_of_nonneg_right (by push_cast;linarith) (by positivity)
/-- Fixed surface price on the original chart, including singular components.
The fallback laws are built from the full incident subset. -/
theorem JetData.nBq7
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:Speeds B₀ l s v₀)(hd:NaturalDeriv k d)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (available:Available k T₀ j₀ d r)(hl:l≤22000)(h3:3∣l)
  (rate:na05 s v₀ g q δ₁)
  (h₃:Triple k d T₀ j₀ P)
  (h₁:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤97∧Orchard.index R≤50 ∧
   Orchard.vertical R≤72*178286∧Origin d T₀ j₀ (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤141∧Orchard.index R≤74 ∧
   Orchard.vertical R≤105*178286-46108∧Origin d T₀ j₀ (R.map toE) 141 74 2)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:PolyBox k N H)(hN:N≤1100000000)
  (haux:pocketWitness k T₀ j₀ 540 H)
  (hb:b₀≤316)(hw:w₀≤145)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀):
  RateCap (B₀.chart E) (Ideal.span {H}) T j₀ (fun _=>1) 2 ((g:ℚ)/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤118093:=by have:=hr.tight;omega
 have hprice:=nBq5 l hc rate.2.2.2.2.2.2.1
 have hlaw:=hH.nbK1
 have hi':=hH.nbK0 hi
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 intro G hG hp hdim
 rw[←load_incident]
 by_contra hex
 let W:=incident G T j₀
 have hW:W⊆T₀:=(show W⊆T from incident_sub).trans hsub
 have hz (z:K) (hw:z∈W):j₀ z∈zeroLocus E G:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=(hj.mid_curve hlaw hi' (by omega:b₀<2130706433) he hbs hwv hr hn
  (by omega)).restrict hG
 have hlevel:=rate.2.2.2.1
 obtain⟨F,inst,φ,δ,R,a,hφ,site,hR,hidx,hm,hsep,hRk,hother,-⟩:=
  hj.bud19 he rate.2.1 (by omega) hp hdim hz (hG (Ideal.mem_span_singleton_self _))
   hH.prime hlaw hi' (by omega) hw hBox hN hV hVd hVw hVk (fun z hz=>hVz z (hW hz))
   hd hcur (by positivity) (by decide:5000≤18000) hprice hprice hex
 have hbatch:=(h₃.restrict hW).harvest site hd hφ.symm hW h₁ h₂
 have rules:=available hW hp hdim hz hother
 exact hex (rules.self hbatch rate he hl h3 (n:=b₀) (w:=a) ⟨R,hR,hm,hsep,hRk⟩
  ⟨hb,by omega,hbs,by omega⟩)
theorem JetData.nBq8
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:Speeds B₀ l s v₀)(hd:NaturalDeriv k d)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (available:Available k T₀ j₀ d r)(hl:l≤22000)(h3:3∣l)
  (rate:na05 s v₀ g q δ₁)
  (h₃:Triple k d T₀ j₀ P)
  (h₁:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤97∧Orchard.index R≤50 ∧
   Orchard.vertical R≤72*178286∧Origin d T₀ j₀ (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (Form k),
   R≠0∧Orchard.ordinary R≤141∧Orchard.index R≤74 ∧
   Orchard.vertical R≤105*178286-46108∧Origin d T₀ j₀ (R.map toE) 141 74 2)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:PolyBox k N H)(hN:N≤1100000000)
  (haux:pocketWitness k T₀ j₀ 540 H)
  (hb:b₀≤316)(hw:w₀≤145)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈thick (j₀ z) (e z))(he':0 < ∑z∈T,e z):
  B₀.Scene H T j₀ e ((g:ℚ)/(l:ℚ)^2) ((118023:ℚ)/l):=by
 have hc:=hr.bounds.2.2.2.1
 exact hjet.ncY9 he hr hn (by omega) (Nat.le_of_dvd he.pos h3)
  hH hi (by omega) hbs hwv hsub ho he' (by positivity)
  (hjet.nBq7 he hd hr hn available hl h3 rate h₃ h₁ h₂
   hH hi hBox hN haux hb hw hbs hwv hsub)
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
variable{ι k:Type} [Field k]{l:ℕ}{cutFrame:Cuts}
theorem nl2C[Fintype ι](pin msg:ι→k)(hz:cutFrame.zBound≤l)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*bill a w cutFrame L m +
   finrank k ↥(facetCollect k a w cutFrame L d n⊓vault pin msg m a w l d n):=by
 rw[show volume a w cutFrame L d n=finrank k (facetCollect k a w cutFrame L d n)
  from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
  (W:=facetCollect k a w cutFrame L d n⊓vault pin msg m a w l d n) (fun i=>channel (pin i) (msg i) m)
  (fun _ hF he=>⟨hF,mem_vault.mpr
   ⟨facetPhysical hz hF,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)
end Aster71.Bevel.Tilt.Mix
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Bevel.Tilt.Mix
def naW8(i:Coord):=i.val-1
theorem nc6v(x:Shape):Finsupp.weight naW8 x=x 2+2*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,naW8,Fin.sum_univ_succ]
<;>omega
variable{k ι:Type} [Field k][Fintype ι]
/-- A joint form for arbitrary received values on 262144 sites. -/
theorem nh0i(pin msg:ι→k)(hi:Fintype.card ι=262144):
  ∃F:Form k,F≠0∧F.totalDegree≤335∧Raw.index F≤145 ∧
   WeightCap naW8 81 F∧altitude 132178 F<249*178286∧accepts pin msg 249 F:=by
 have h:=nl2C (cutFrame:=cutRidge) (l:=145) pin msg (by decide)
  335 145 421 249 132178 (249*178286)
 have hvol:volume 335 145 cutRidge 421 132178 (249*178286)=428518121789326:=RidgeVolume
 rw[hi,hvol,nc0y] at h
 have hpos:∃F∈(facetCollect k 335 145 cutRidge 421 132178 (249*178286)⊓vault pin msg 249 335 145 145 132178 (249*178286)),F≠0:=by
  by_contra! hn
  have he:(facetCollect k 335 145 cutRidge 421 132178 (249*178286)⊓vault pin msg 249 335 145 145 132178 (249*178286))= ⊥ :=
   eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (hn F hF)
  rw[he,finrank_bot] at h
  omega
 obtain⟨F,hF,hn⟩:=hpos
 obtain⟨h₁,h₂⟩:=mem_vault.mp hF.2
 obtain⟨h₃,h₄⟩:=(physical_iff (by decide:0<249*178286)).mp h₁
 refine⟨F,hn,(full_box.mp h₃).1,(full_box.mp h₃).2,?_,h₄,h₂⟩
 intro x hx
 rw[nc6v]
 exact(Bevel.Tilt.Mix.tile.mp (series_mem.mp hF.1 x hx).1).2.2.1.2.2.1
variable[CharP k 2130706433]
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- The same form works for every polynomial of degree at most 131071+1107
with at least 178286 agreements, independently of the number of labels. -/
theorem nBA5(pin msg:ι→k)(hi:Fintype.card ι=262144)(inj:Function.Injective pin):
  ∃F:Form k,F≠0∧F.totalDegree≤335∧Raw.index F≤145 ∧
   WeightCap naW8 81 F∧altitude 132178 F<249*178286∧accepts pin msg 249 F ∧
   ∀(P:Polynomial k) (J:Finset ι),P.natDegree≤132178 →
    178286≤J.card→(∀i∈J,P.eval (pin i)=msg i) →
    eval (point E P) (toE F)=0:=by
 obtain⟨F,hF,hb,hw,he,ht,ha⟩:=nh0i pin msg hi
 refine⟨F,hF,hb,hw,he,ht,ha,?_⟩
 intro P J hp hc hx
 obtain⟨T,hsub,hn⟩:=Finset.exists_subset_card_eq hc
 rw[←aeval_eq_eval, ←thick_one]
 exact order_at (j:=0) (g:=46108) inj hp hn (fun i hi=>hx i (hsub hi))
  (by rw[mul_zero,add_zero,hn];exact ht) ha
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Raw Layers
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H G:Form k}
 {S A:Finset (Form k)}{y:K→ Coord→E}
def nbE8(S:Finset (Form k)):= ∑H∈S,H.totalDegree
def nbM0(S:Finset (Form k)):= ∑H∈S,Raw.index H
structure Pack19(fam:Family) (y:K→ Coord→E) (F:Form k) (S:Finset (Form k)):Prop where
 atom:∀H∈S,Atom F H
 disjoint:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)
 divides:(∏H∈S,H)∣F
 degree:nbE8 S≤F.totalDegree
 order:nbM0 S≤Raw.index F
 coverage:∀T⊆fam.labels,(locus y T F).card≤F.totalDegree + ∑H∈S,(locus y T H).card
theorem ns2h(hf:F≠0)(hi:Set.InjOn (fun z=>y z 0) (fam.labels:Set K)):
  ∃S:Finset (Form k),Pack19 fam y F S:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hf rfl)
 | h₂ F hu=>
  refine⟨∅,by simp,by simp,by simp,by simp[nbE8],by simp[nbM0],?_⟩
  intro T _
  simp[locus_unit hu]
 | h₃ F H hF hp ih=>
  obtain⟨S,hS⟩:=ih hF
  have he:=totalDegree_mul_of_isDomain hp.ne_zero hF
  have hu:=index_mul hp.ne_zero hF
  have atom (G) (hg:G∈S):Atom (H*F) G:=
   ⟨(hS.atom G hg).prime,(hS.atom G hg).divides.trans (dvd_mul_left ..),(hS.atom G hg).positive⟩
  by_cases skip:Raw.index H=0∨H∣F
  · refine⟨S,atom,hS.disjoint,hS.divides.trans (dvd_mul_left ..),
     hS.degree.trans (by omega),hS.order.trans (by omega),?_⟩
    intro T ht
    have h₀:=hS.coverage T ht
    rw[locus_mul]
    rcases skip with hz|⟨Q,hq⟩
    · have hb:(locus y T H).card≤H.totalDegree:=locus_zero hp hz (hi.mono ht)
      exact(card_union_le ..).trans (by omega)
    have hs:locus y T H⊆locus y T F:=by
     rw[hq,locus_mul]
     exact subset_union_left
    rw[union_eq_right.mpr hs]
    omega
  push Not at skip
  have ha:Atom (H*F) H:=⟨hp,dvd_mul_right ..,Nat.pos_of_ne_zero skip.1⟩
  have hn:H∉S:=fun hm=>skip.2 (hS.atom H hm).divides
  have hpair (G) (hg:G∈S):IsRelPrime (toE H) (toE G):=by
   apply(ha.typeCap (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mpr
   intro hd
   exact skip.2 (((local_dvd hp ha.degree_pos).mp hd).trans (hS.atom G hg).divides)
  refine⟨insert H S,?_,?_,?_,?_,?_,?_⟩
  · intro G hg
    rcases mem_insert.mp hg with rfl|hg
    · exact ha
    exact atom G hg
  · intro G hg J hj hne
    rcases mem_insert.mp hg with rfl|hg'<;>rcases mem_insert.mp hj with rfl|hj'
    · exact False.elim (hne rfl)
    · exact hpair J hj'
    · exact(hpair G hg').symm
    exact hS.disjoint G hg' J hj' hne
  · rw[prod_insert hn]
    exact mul_dvd_mul (dvd_refl _) hS.divides
  · rw[nbE8,sum_insert hn,he]
    exact Nat.add_le_add_left hS.degree _
  · rw[nbM0,sum_insert hn,hu]
    exact Nat.add_le_add_left hS.order _
  intro T ht
  have h₀:=hS.coverage T ht
  rw[locus_mul,sum_insert hn]
  exact(card_union_le ..).trans (by omega)
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Raw Layers
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H G:Form k}
 {S A:Finset (Form k)}{y:K→ Coord→E}
open Koala73.Pivot7101
structure Launch19(ρ:K →+* k) (fam:Family) (F:Form k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤335
 thin:Raw.index F≤145
 tilt:WeightCap naW8 81 F
 head:altitude 132178 F<249*178286
 vanishes:∀z∈fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0
theorem noW8(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃F:Form k,Launch19 ρ fam F E:=by
 obtain⟨F,hF,hd,hw,hc,ha,_,hit⟩:=nBA5 (E:=E) (grid ρ) (word ρ fam)
  IRSProfile.card_index (grid_inj ρ)
 refine⟨F,⟨hF,hd,hw,hc,ha,fun z hz=> ?_⟩⟩
 obtain⟨s,hs,hh⟩:=chosen ρ fam hz
 exact hit ((fam.g z).map ρ) s ((Polynomial.natDegree_map_le ..).trans (fit z hz)) hs.ge hh
theorem Launch19.box(h:Launch19 ρ fam F E)(hh:Atom F H):
  PolyBox k (249*178286) (toE H):=
 polyBox_map (Raw.altitude_iff.mp ((altitude_factors 132178 h.ne hh.divides).trans h.head.le))
theorem Launch19.pack(h:Launch19 ρ fam F E)(g:MidConcrete k fam (fieldJet E ρ fam)):
  ∃S:Finset (Form k),Pack19 fam (fieldJet E ρ fam) F S:=
 ns2h h.ne g.jets.values
theorem nl94(G:Form k):
  Raw.index G-G.totalDegree≤weightedTotalDegree naW8 G:=by
 apply Nat.sub_le_iff_le_add.mpr
 apply Finset.sup_le
 intro x hx
 have h₁:x.degree≤G.totalDegree:=le_sup (f:=Finsupp.degree) hx
 have h₂:Finsupp.weight naW8 x≤weightedTotalDegree naW8 G:=
  le_sup (f:=fun y=>Finsupp.weight naW8 y) hx
 change ord x≤_
 rw[ord_eq]
 rw[deg_eq] at h₁
 rw[nc6v] at h₂
 omega
theorem nCH6(h:(∏H∈S,H)≠0):
  (∑H∈S,(Raw.index H-H.totalDegree))≤weightedTotalDegree naW8 (∏H∈S,H):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert H S hn ih=>
  rw[prod_insert hn] at h
  have h₁:=left_ne_zero_of_mul h
  have h₂:=right_ne_zero_of_mul h
  rw[sum_insert hn,prod_insert hn,weightedTotalDegree_mul _ _ _ h₁ h₂]
  exact Nat.add_le_add (nl94 _) (ih h₂)
theorem Pack19.gap(a:Pack19 fam y F S)(h:Launch19 ρ fam F E):
  (∑H∈S,(Raw.index H-H.totalDegree))≤81:=by
 obtain⟨D,hd⟩:=a.divides
 have h₀:=h.ne
 have h₁:weightedTotalDegree naW8 F≤81:=Finset.sup_le h.tilt
 rw[hd] at h₀ h₁
 rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at h₁
 exact(nCH6 (left_ne_zero_of_mul h₀)).trans (by omega)
end Aster71.Contact
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L H:Poly E}{e:K→ℕ}{α:ℚ}{T₀:Finset K}
local notation "ν" => algebraMap (Polynomial k) E
open Census Koala73.Loom
open Layers
variable{N:ℕ}
/-- The solid estimate from one independent short equation on the subset. -/
theorem JetData.nen2
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:PolyBox k N H)(hN:N≤1100000000)
  (hb:b₀≤251)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈thick (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.Scene H T j₀ e ((7766500000:ℚ)/(l:ℚ)^2) ((118023:ℚ)/l):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 refine hjet.ncY9 he hr (by omega) (by omega) (Nat.le_of_dvd he.pos h3)
  hH hi (by omega) hbs hwv hsub ho hw (by positivity) ?_
 exact((hjet.sub hsub (le_refl 3)).mid_solid he hι hd hchar hr hn hn' hl h3 ha
  hH.nbK1 hbs hwv (hH.nbK0 hi) hb hH.prime hBox hN haux).mono
   (div_le_div_of_nonneg_right (by norm_num) (by positivity))
/-- Specialization to a pocket witness available on the full sample. -/
theorem JetData.nEC1
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:PolyBox k N H)(hN:N≤1100000000)
  (hb:b₀≤251)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (haux:pocketWitness k T₀ j₀ 540 H)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈thick (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.Scene H T j₀ e ((7766500000:ℚ)/(l:ℚ)^2) ((118023:ℚ)/l):=by
 obtain⟨V,hV,hVd,_,hVk,hVz⟩:=haux
 exact hjet.nen2 he hι hd hchar hr hn hn' hl h3 ha hH hi hBox hN hb hbs hwv
  ⟨V,hV,hVd.trans (by decide),hVk,fun z hz=>hVz z (hsub hz)⟩ hsub ho hw
end Aster71
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
theorem JetData.nf17
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521):
  Pole.Cluster.Available k T j₀ d r:=by
 intro S G hS hp hdim hz haux
 exact(hjet.sub hS (le_refl 3)).ncp4 hι hd hchar hr hn hn' hmax hp hdim hz haux
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests
theorem measure(a u:ℕ)(hs:33*v≤ s)(hv:0<v):
  ∃B:Box J,Measure18 v B a u 120 (s:ℚ)∧Speeds B 120 (s/20) v ∧
   120*v≤B.a:=by
 have hp:0<20*v:=by omega
 have hd:6*(20*v)≤6*s:=by omega
 have h₀:=standard hp hd
 refine⟨scalarBox _ _ hp hd,⟨⟨h₀,?_,dvd_mul_right ..⟩,by decide,?_,?_⟩,
  ⟨h₀.first,h₀.second,by decide,by omega,hv,?_,?_⟩,?_⟩
 · change 6*(20*v)<6*s
   omega
 · change ((6*s:ℕ):ℚ)*20=120*↑s
   push_cast
   ring
 · change 6*(20*v)=120*v
   omega
 · change 120*(s/20)≤6*s
   omega
 · change 120*v≤6*(20*v)
   omega
 · change 120*v≤6*s
   omega
section
variable(c:Context b κ₀ ι d j T₀ n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (hH:TypeCap H a u)(hd:pderiv 3 H≠0)
  (hBox:PolyBox k L H)(hL:L≤1100000000)(aux:pocketWitness k T₀ j 540 H)
include c hn sub hH hd
include data hBox hL aux in
theorem Context.global(ha:a≤335)(hu:u≤145)(pl:Plan P.natDegree s v z g m)
  (hp:paid19 s v z):na1a H T j (20*s) v z 354069:=by
 obtain⟨B,hg,he,_,_⟩:=hp.measure
 refine⟨120,B,⟨hg.toRoom,hg.pos,hg.hor,hg.vert⟩,?_⟩
 intro S hS _ e ho hw
 exact c.scene hn data (hS.trans sub) pl he hg.toRoom.toStandard hH ha hu hd hBox hL aux ho hw
include data hBox hL aux in
theorem Context.personal(ha:a≤316)(hu:u≤145)
  (rate:na05 s v z q g)(hbs:2*(a-1)≤ s)(hwv:2*(u-3)+1≤v):
  na1a H T j (20*s) v z 118023:=by
 obtain⟨B,hg,he,_⟩:=measure H.totalDegree (idx H) rate.1 (by omega)
 rw[Nat.mul_div_cancel_left _ (by decide:0<20)] at he
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 exact c.jets.nBq8 he c.natDeriv c.valid hn
  (c.jets.nf17 c.lift c.natDeriv c.char c.valid c.length c.top c.max)
  (by decide) (by decide) rate data.triple data.one data.two hH hd hBox hL aux
  ha hu hbs hwv (hS.trans sub) ho hw
theorem Context.back(ha:a≤335)
  (hs:33*v≤ s)(hbs:40*(a-1)≤ s)(hwv:2*(u-3)+1≤v):
  na1a H T j s v (118023^2) 118023:=by
 obtain⟨B,hg,he,_⟩:=measure H.totalDegree (idx H) hs (by omega)
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 have rate:=c.valid.bounds
 push_cast
 exact c.jets.nBq6 (l:=120) he c.valid hn (by change 120≤r.c;omega) (by decide) hH hd (by omega)
  (by omega) hwv (hS.trans sub) ho hw
include hBox hL in
theorem Context.solid(ha:a≤251)
  (hs:33*v≤ s)(hbs:40*(a-1)≤ s)(hwv:2*(u-3)+1≤v)
  (hx:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧ShortEq k V ∧
   ∀z∈T₀,eval (j z) V=0):na1a H T j s v 7766500000 118023:=by
 obtain⟨B,hg,he,hv⟩:=measure H.totalDegree (idx H) hs (by omega)
 obtain⟨V,hV,hVd,hVk,hVz⟩:=hx
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 exact c.jets.nen2 he c.lift c.natDeriv c.char c.valid c.length c.top
  (by decide) (by decide) hv hH hd hBox hL ha (by omega) hwv
  ⟨V,hV,hVd,hVk,fun x h=>hVz x (sub (hS h))⟩ (hS.trans sub) ho hw
end
end Aster71.Orchard
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
structure Minimal19(ρ:K →+* k) (fam:Family) (F:Form k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop extends Launch19 ρ fam F E where
 least:∀G:Form k,Launch19 ρ fam G E→F.totalDegree≤G.totalDegree
theorem Launch19.minimize(h:Launch19 ρ fam F E):∃G:Form k,Minimal19 ρ fam G E:=by
 have h₀:∃n, ∃G:Form k,Launch19 ρ fam G E∧G.totalDegree=n:=
  ⟨_,F,h,rfl⟩
 obtain⟨G,hg,hn⟩:=Nat.find_spec h₀
 refine⟨G,hg,fun P hp=> ?_⟩
 rw[hn]
 exact Nat.find_min' h₀ ⟨P,hp,rfl⟩
namespace Minimal19
variable(h:Minimal19 ρ fam F E)
include h
theorem regular(a:Atom F H)(hi:3∈(toE H).vars):
  ∃z∈hits fam jets H,eval (jets z) (pderiv 3 (toE H))≠0:=by
 have hdeg:=(degree_factor h.ne a.divides).trans h.low
 have hd:=active_partial ((base_degree (E:=E) H).le.trans_lt
  (hdeg.trans_lt (by decide:335<2130706433))) hi
 have hd':=partial_degree 3 hd
 rw[pderiv_map] at hd hd'
 rw[base_degree,base_degree] at hd'
 have hd₀:pderiv 3 H≠0:=by
  intro hh
  exact hd (by rw[hh,map_zero])
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=
  cap_equiv.mp ((base_index (E:=E) H).le)
 have hu:Raw.index (pderiv 3 H)≤Raw.index H:=by
  rw[←base_index (E:=E),←pderiv_map]
  exact cap_equiv.mpr ((hw.pd 3).mono (Nat.sub_le ..))
 by_contra! hx
 obtain⟨J,hJ⟩:=a.divides
 have h₀:=h.ne
 rw[hJ] at h₀
 have hj:=right_ne_zero_of_mul h₀
 have hv (z) (hz:z∈fam.labels):eval (jets z) (toE (pderiv 3 H*J))=0:=by
  have hh:=h.vanishes z hz
  rw[hJ,map_mul,map_mul,mul_eq_zero] at hh
  rw[map_mul,map_mul,mul_eq_zero,←pderiv_map]
  exact hh.imp_left (fun he=>hx z (mem_filter.mpr ⟨hz,he⟩))
 have hb:(pderiv 3 H*J).totalDegree<F.totalDegree:=by
  rw[totalDegree_mul_of_isDomain hd₀ hj,hJ,totalDegree_mul_of_isDomain a.prime.ne_zero hj]
  omega
 apply hb.not_ge
 refine h.least _ ⟨mul_ne_zero hd₀ hj,hb.le.trans h.low,le_trans ?_ h.thin,?_,
  lt_of_le_of_lt ?_ h.head,hv⟩
 · rw[index_mul hd₀ hj,hJ,index_mul a.prime.ne_zero hj]
   exact Nat.add_le_add_right hu _
 · have hx':weightedTotalDegree naW8 F≤81:=Finset.sup_le h.tilt
   rw[hJ,weightedTotalDegree_mul _ _ _ a.prime.ne_zero hj] at hx'
   have he:WeightCap naW8 (weightedTotalDegree naW8 H) H:=
    Finset.sup_le_iff.mp le_rfl
   have hj':WeightCap naW8 (weightedTotalDegree naW8 J) J:=
    Finset.sup_le_iff.mp le_rfl
   exact((he.pd 3).mul hj').mono (by omega)
 rw[altitude_mul hd₀ hj,hJ,altitude_mul a.prime.ne_zero hj]
 exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (partial_height 3 hd₀ 132178)) _
theorem accessible(a:Atom F H)(hi:3∈(toE H).vars):
  Accessible (Ideal.span {toE H}):=by
 obtain⟨z,hz,hz'⟩:=h.regular a hi
 have hp:=(a.typeCap (E:=E)).prime
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨_,hp.ne_zero,rfl⟩,E,
  inferInstance,inferInstance,jets z,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap E E) (toE H)=toE H:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact marked hp (mem_filter.mp hz).2 hz'
end Minimal19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests
variable{wide:Bool}
structure Ground(base:MidConcrete k f j) (wide:Bool):Prop where
 frame:∃(ι₀:K →+* k) (P:Polynomial (Poly E)),
  Context base.basis ι₀ base.ι base.d j f.labels primeK base.rate ∧
  2*base.rate.beta≤primeK∧Data k base.d j f.labels P ∧
  wide=decide (4≤P.natDegree)
 pocket:Nonempty (Supply f.labels j 540 235 540 (pocketRow k f.labels j 540) Entry.pocketSum)
theorem ground[CharP k primeK][Infinite k](fit:Contact.Fits f 132178)
  (base:MidConcrete k f (fieldJet E ρ f)):∃wide,Ground base wide:=by
 obtain⟨ι₀,c,hn⟩:=context base
 obtain⟨P,hP⟩:=supply ρ fit c.natDeriv
 exact⟨_,⟨ι₀,P,c,hn,hP,rfl⟩,⟨Entry.pocket_supply ρ f (fun {_} h=>fit _ h)⟩⟩
structure Active(k:Type) [Field k] [Algebra (Polynomial k) E] (H:Poly E) (a u:ℕ):Prop
  extends TypeCap H a u where
 hi:3∈H.vars
 ha:a≤335
 hu:u≤145
 hp:PolyBox k (249*178286) H
 openPt:Accessible (Ideal.span {H})
namespace Active
variable{base:MidConcrete k f j}
variable(hH:Active k H a u)
include hH
theorem derivative:pderiv 3 H≠0:=
 active_partial (hH.degree.le.trans_lt (hH.ha.trans_lt (by decide:335<primeK))) hH.hi
theorem low:3≤u:=hH.mem_index hH.hi
theorem pocket(c:Ground base wide)
  (ho:nae3 540 235 a u 0 0 0≤187475410):
  pocketWitness k f.labels j 540 H:=
 c.pocket.some.pocketAux (Prior.none ..) hH.toTypeCap hH.derivative
  isRelPrime_one_left Dp (nai8.checked hH.degree_pos (by have:=hH.low;omega) ho)
theorem short(c:Ground base wide)
  (hc:naY9 a u=true∨nae3 540 235 a u 0 0 0≤187475410):
  ∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧ShortEq k V ∧
   ∀z∈f.labels,eval (j z) V=0:=by
 rcases hc with hc|hc
 · obtain⟨V,hV,hVd,_,hVk,hVz⟩:=base.supply'.auxiliary (Prior.none ..)
    hH.toTypeCap hH.derivative isRelPrime_one_left Dp
    (naY9.sound hH.degree_pos (by have:=hH.low;omega) hc)
   exact⟨V,hV,hVd.trans Dp,hVk,hVz⟩
 obtain⟨V,hV,hVd,_,hVk,hVz⟩:=hH.pocket c hc
 exact⟨V,hV,hVd.trans Dp,hVk,hVz⟩
theorem chart(c:Ground base wide)(sub:T⊆f.labels)
  (ht:naF7 a u s v z L wide):na1a H T j s v z L:=by
 obtain⟨κ,P,fr,hn,data,hw⟩:=c.frame
 have hu:=hH.low
 rcases ht with ⟨rfl,hb,hs,hv,rfl|⟨ha,rfl,hc⟩⟩|⟨ho,hfx|hcx⟩
 · exact fr.back hn sub hH.toTypeCap hH.derivative hH.ha hs hb (by omega)
 · exact fr.solid hn sub hH.toTypeCap hH.derivative hH.hp Dp ha hs hb (by omega)
    (hH.short c hc)
 · rcases hfx with ⟨rfl,⟨hh,rfl,rfl,rfl⟩|⟨hh,rfl,rfl,rfl⟩⟩
   · have hq:4≤P.natDegree:=of_decide_eq_true (hw.symm.trans hh)
     exact fr.global hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.pocket c ho)
      hH.ha hH.hu (.higher hq) nEw1
   have hq:P.natDegree≤3:=by
    have:=of_decide_eq_false (hw.symm.trans hh)
    omega
   exact fr.global hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.pocket c ho)
    hH.ha hH.hu (.cubic hq) nEy0
 rcases hcx with ⟨rfl,ha,hs,hb,hv,hr⟩
 have hz:∃i,na05 (s/20) v z i (topδ19 z):=by
  rcases hr with h|h|h<;>exact⟨_,h⟩
 obtain⟨q,hq⟩:=hz
 rw[hs]
 exact fr.personal hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.pocket c ho)
  ha hH.hu hq (by omega) (by omega)
end Active
end Aster71.Orchard
end
end
end
