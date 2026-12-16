import ProximityPrize.SubmissionBinaryLower.WeightedResultant
import ProximityPrize.SubmissionBinaryLower.PriceTarget
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open B6401Params B6401ContactKerD B6402LocalMoments B6402DimensionBudget B6402OrderProfile
open B6402ProfileBudget B6402ProfileCosts B6402EndpointBudget B6402LinearCertificate B6402PriceRows
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

def weightedCost (p : Plan) (d k : ℕ) (t h : ℚ) : ℚ :=
  let mk := mult p.m d k
  let r := (rankKerD (mk-k) (p.s-1):ℚ)
  ((rankKerD mk p.s:ℚ)-r)*(t+1)+h*r-
    (p.q:ℚ)*((localMoment mk p.s:ℚ)-localMoment (mk-k) (p.s-1))

def target (p : Plan) (d : ℕ) (h : ℚ) : Row :=
  let t := (p.cap:ℚ)-p.s*h
  let f k := weightedCost p d k t h/((p.m:ℚ)*p.m)
  ⟨[(0,f 0),(1,f 1),(2,f 2),(3,f 3),(22,-slope p*(t+1))],rhs p h⟩

def holds (p : Plan) (d : ℕ) (h : ℚ) (x : Fin 23 → ℚ) : Prop :=
  B6402LinearCertificate.lhs (target p d h) x < (target p d h).bound

theorem target_formula (p : Plan) (d : ℕ) (h : ℚ) (x : Fin 23 → ℚ) :
    holds p d h x ↔
      let t := (p.cap:ℚ)-p.s*h
      let f k := weightedCost p d k t h/((p.m:ℚ)*p.m)
      x 0*f 0+x 1*f 1+x 2*f 2+x 3*f 3-x 22*(slope p*(t+1))<B6402EndpointBudget.rhs p h := by
  rw [holds,row_lhs]; simp [target]; constructor <;> intro h <;> linarith only [h]

theorem interpolate_height (p : Plan) (d : ℕ) (h l u : ℚ) (x : Fin 23 → ℚ)
    (hl : l≤h) (hu : h≤u) (L : holds p d l x) (U : holds p d u x) : holds p d h x := by
  rw [target_formula] at L U ⊢
  dsimp only at L U ⊢
  by_cases eq : l=u
  · have e : h=l := by linarith
    exact e ▸ L
  let t := (h-l)/(u-l)
  have pos : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) eq)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hl) pos.le
  have ht' : t≤1 := (div_le_one pos).mpr (by linarith)
  have e : h=(1-t)*l+t*u := by dsimp [t]; field_simp; ring
  let gain (v : ℚ) := let j := (p.cap:ℚ)-p.s*v
    let g i := weightedCost p d i j v/((p.m:ℚ)*p.m)
    B6402EndpointBudget.rhs p v-(x 0*g 0+x 1*g 1+x 2*g 2+x 3*g 3-x 22*(slope p*(j+1)))
  have aff : gain h=(1-t)*gain l+t*gain u := by
    rw [e]; unfold gain B6402EndpointBudget.rhs weightedCost; ring
  have al : 0<gain l := sub_pos.mpr L
  have au : 0<gain u := sub_pos.mpr U
  apply sub_pos.mp
  change 0<gain h
  rw [aff]
  by_cases z : t=0
  · simpa [z] using al
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') al.le)
      (mul_pos (lt_of_le_of_ne ht (Ne.symm z)) au)

private theorem by_count {I : Type*} [Fintype I] (k : I → ℕ) (hk : ∀ i,k i≤3) (f : ℕ → ℤ) :
    (∑ i,f (k i))=(count k 0:ℤ)*f 0+(count k 1:ℤ)*f 1+(count k 2:ℤ)*f 2+(count k 3:ℤ)*f 3 := by
  classical
  have each i : f (k i)= (if min (k i) 3=0 then f 0 else 0)+(if min (k i) 3=1 then f 1 else 0)+
      (if min (k i) 3=2 then f 2 else 0)+(if min (k i) 3=3 then f 3 else 0) := by
    have := hk i
    rcases (show k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 by omega) with e|e|e|e <;> simp [e]
  simp only [each,Finset.sum_add_distrib]
  simp [count,←Finset.sum_filter]

private theorem scale_cost (n m : ℚ) (hn : 0<n) (hm : 0<m)
    (a b c e f g i j tilt x l v K extra : ℚ)
    (h : a/n*(f/m)+b/n*(g/m)+c/n*(i/m)+e/n*(j/m)-x*(tilt*K)<(v-tilt*l)*K+extra/(n*m)) :
    a*f+b*g+c*i+e*j < (v+tilt*(x-l))*(n*m)*K+extra := by
  have hp := mul_pos (sub_pos.mpr h) (mul_pos hn hm)
  have eq : ((v-tilt*l)*K+extra/(n*m)-(a/n*(f/m)+b/n*(g/m)+c/n*(i/m)+e/n*(j/m)-x*(tilt*K)))*(n*m)
      =(v+tilt*(x-l))*(n*m)*K+extra-(a*f+b*g+c*i+e*j) := by field_simp; ring
  exact sub_pos.mp (eq ▸ hp)

theorem weighted_paid {I : Type*} [Fintype I] (p : Plan) (d WF H T : ℕ)
    (k : I → ℕ) (hk : ∀ i,k i≤3) (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count k j:ℚ)/N)
    (hm : 0<p.m) (cap : T+p.s*H=p.cap) (ht : H≤T) (hw : WF≤p.W) (hhi : WF≤p.WFhi)
    (lower : p.lo≤x 22) (upper : x 22≤p.hi) (proper : p.lo<p.hi) (coord : x 22*wY≤WF)
    (ok : holds p d H x) :
    (∑ i,fee (mult p.m d (k i)) p.s p.q T H (k i)) <
      sourceSize wY p.W p.s p.q T-sourceSize wY (p.W-WF) (p.s-1) p.q (T-H) := by
  let f j := fee (mult p.m d j) p.s p.q T H j
  have hsum := by_count k hk f
  have natcost (j : ℕ) : weightedCost p d j T H=(f j:ℚ) := by
    dsimp [weightedCost,f]; rw [fee_formula _ _ _ _ _ _ ht]; push_cast; rfl
  have tt : (p.cap:ℚ)-p.s*H=T := by
    have he : (T:ℚ)+p.s*H=p.cap := by exact_mod_cast cap
    linarith only [he]
  have nn : (0:ℚ)<N := by decide
  have mm : (0:ℚ)<p.m := by exact_mod_cast hm
  have c0 : x 0=(count k 0:ℚ)/N := counts 0
  have c1 : x 1=(count k 1:ℚ)/N := counts 1
  have c2 : x 2=(count k 2:ℚ)/N := counts 2
  have c3 : x 3=(count k 3:ℚ)/N := counts 3
  rw [target_formula] at ok
  dsimp only at ok c0 c1 c2 c3
  unfold B6402EndpointBudget.rhs at ok
  dsimp only at ok
  rw [tt,natcost,natcost,natcost,natcost,c0,c1,c2,c3] at ok
  have hs := scale_cost N ((p.m:ℚ)*p.m) nn (mul_pos mm mm) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa only [mul_assoc] using ok)
  have gap := gap_from_endpoints p.W WF p.m p.s hm hw p.lo p.hi (x 22) lower upper proper coord
  have src := source_budget wY p.W WF p.WFhi p.s p.q T H (by decide) ht hhi _ gap
  unfold secant at src
  dsimp only at src
  unfold B6402EndpointBudget.slope at hs
  change (∑ i,f (k i))<_
  rw [hsum]
  apply (Int.cast_lt (R:=ℚ)).mp
  push_cast
  nlinarith only [hs,src]

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
