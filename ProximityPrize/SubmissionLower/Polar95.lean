import ProximityPrize.SubmissionLower.Polar95Power
import ProximityPrize.SubmissionLower.Basis95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91.Polar95
open Finset
open K1_13 (Shape)
open K1_13_6_2_4_1
noncomputable section

def point (x y r s t : ℚ) (w : Wide) : Pair :=
  let px := (w.L.b:ℚ) - r*w.u - s*w.v
  let py := (w.L.j:ℚ) - 4*r*w.u - t*w.v
  (x*px + y*py,py)

private theorem rowCount (J:Finset (Fin 5)) (f:Fin 5→ℕ) :
    (∑i,positiveDiagonal J i*f i)=(∑i,f i) + ∑i∈J,f i := by
  have he (i:Fin 5): positiveDiagonal J i*f i=f i+(if i∈J then f i else 0) := by
    rw [positiveDiagonal_apply]
    split <;> omega
  simp only [he,sum_add_distrib,sum_ite_mem,univ_inter]

private theorem point_sum (x y r s t : ℚ) (c:Fin 5→Wide) (J:Finset (Fin 5)) :
    point x y r s t (sum91 c (positiveDiagonal J)) =
    (∑i,point x y r s t (c i)) + ∑i∈J,point x y r s t (c i) := by
  refine Prod.ext ?_ ?_
  all_goals
    simp only [point,sum91,Prod.fst_sum,Prod.snd_sum,Prod.fst_add,Prod.snd_add,
      rowCount,Nat.cast_add,Nat.cast_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      mul_sub,← Finset.mul_sum]
  all_goals ring

def amount (c:Fin 5→Wide) (x y r s t : ℚ) : ℚ :=
  let a := point x y r s t
  wedge (a (c 0)) (a (c 1)) (a (c 2)) (a (c 3)) (a (c 4))

theorem point_charge (c:Fin 5→Wide) (x y r s t : ℚ) :
    (∑ J∈(univ:Finset (Fin 5)).powerset,(-1:ℚ)^(5-J.card) *
       face (point x y r s t (sum91 c (positiveDiagonal J)))) =
      amount c x y r s t := by
  simpa only [point_sum,Polar.cube,card_univ,Fintype.card_fin,amount] using
    power (fun i=>point x y r s t (c i)) (∑i,point x y r s t (c i))

def mult (a:ℚ) := 1+2*a
def slope (a:ℚ) := (-220/9- (5/6)*mult a)/80

def geom (a:ℚ) (W:Wide) : ℚ :=
  let b:ℚ := W.L.b
  let j:ℚ := W.L.j
  let u:ℚ := W.u
  let v:ℚ := W.v
  60*((terms b j (j/3) (1/2) 2 (2/3)).step5 (2*u) +
    (terms (b-u) (j-4*u) ((j-4*u)/3) (1/2+a) 8 (8/3)).step5 (2*v))

theorem decompose (a:ℚ) (W:Wide) : geom a W =
    face (point (10/3) (-25/18) 0 0 0 W) - face (point (10/3) (-25/18) 1 0 0 W) +
    (face (point (5/6) (slope a) 1 0 0 W) - face (point (5/6) (slope a) 1 (mult a) 16 W)) := by
  simp only [geom,point,face,slope,mult,Quartic.step5,terms]
  ring

def prices (a:ℚ) (c:Fin 5→Wide) : ℚ :=
  amount c (10/3) (-25/18) 0 0 0 - amount c (10/3) (-25/18) 1 0 0 +
  (amount c (5/6) (slope a) 1 0 0 - amount c (5/6) (slope a) 1 (mult a) 16)

theorem charge (a:ℚ) (c:Fin 5→Wide) :
    (∑ J∈(univ:Finset (Fin 5)).powerset,(-1:ℚ)^(5-J.card) *
       geom a (sum91 c (positiveDiagonal J))) = prices a c := by
  simp only [decompose,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,point_charge,prices]

def bill (b B J : ℕ) : ℕ :=
  14888584302574080*B + (26809705127756160+4431122174200960*(b-13))*J

theorem charges (b t:ℕ) (hb:13≤b) (q:Shape) :
    prices ((b:ℚ)-2) (caps ⟨b,12,t⟩ ⟨b,12,t⟩ q) = bill b q.b q.j := by
  have hp : max b (12+1)=b := max_eq_left hb
  norm_num [prices,amount,wedge,point,slope,mult,bill,caps,gamma,lam,
    Contact83Low48BentSupport.lifted,Contact83Low48BentSupport.graph,
    K1_13.taylorLength,hp,Nat.cast_sub (show 1≤b by omega),Nat.cast_sub hb]
  ring
end
end Jet91.Polar95

