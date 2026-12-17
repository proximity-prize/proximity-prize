import ProximityPrize.SubmissionLower.Fro97Count
import ProximityPrize.SubmissionLower.Fro97Thin

/-! Count the p-residue classes of the high two-coordinate projection.
A residue rectangle has a triangular cut in the last two coordinates.
Lower endpoints in its four coordinates control all three quotient caps. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
namespace Fro97
open Finset
open K1_13 (Shape)
open Koala6979.Part27 Koala6979.Proof07.Prefix
open Koala6979.Part41.Pivot87
noncomputable section

abbrev width:ℕ:=177558870
abbrev count:ℕ:=12
local notation "q" => K1.p

def x0 (B:Shape) (u j a c:ℕ) :ℕ:=(B.b-(u+a+c)*width)/q
def x1 (B:Shape) (u j a c:ℕ) :ℕ:=(B.j-(2*u+j+c)*width)/q
def x3 (B:Shape) (u j a c:ℕ) :ℕ:=(B.t-j*width)/q

def parcel (B:Shape) (u j a c:ℕ) : Finset Quad:=
  if j≤u ∧ u-j<count then rectangle (x0 B u j a c) (x1 B u j a c) (x3 B u j a c)
  else ∅

def quota (B:Shape) (u j a c:ℕ):ℕ:=
  if j≤u ∧ u-j<count then rectFast (x0 B u j a c) (x1 B u j a c) (x3 B u j a c)
  else 0

def tally (f:ℕ→ℕ):ℕ→ℕ
  | 0=>0
  | n+1=>tally f n + f n

theorem tally_sum (f:ℕ→ℕ) (n:ℕ) : tally f n=∑ i∈range n,f i:=by
  induction n with
  | zero=>simp [tally]
  | succ n ih=>rw [tally,ih,sum_range_succ]

def table (B:Shape) (u:ℕ):ℕ:=
  tally (fun j=>tally (fun a=>tally (quota B u j a) count) count) count

abbrev Band:=Σ _j:ℕ,Σ _a:ℕ,Σ _c:ℕ,Quad

def band (B:Shape) (u:ℕ):Finset Band:=
  (range count).sigma fun j=>(range count).sigma fun a=>(range count).sigma fun c=>parcel B u j a c

theorem band_card (B:Shape) (u:ℕ) : (band B u).card=table B u:=by
  have eq (j a c:ℕ):(parcel B u j a c).card=quota B u j a c:=by
    simp only [parcel,quota]
    split
    · exact rect_eq _ _ _
    rfl
  simp only [band,table,tally_sum,card_sigma,eq]

abbrev Pair:=Σ _:ℕ,ℕ
abbrev Bin:=Σ _u:ℕ,Band × Pair × Pair
def bins (B:Shape) (s:ℕ):Finset Bin:=
  (range (2*count-1)).sigma fun u=>band B u ×ˢ tip width (s-u*width) ×ˢ square width

def charge (w:ℕ→ℕ) (s:ℕ):ℕ:=
  tally (fun u=>w u * (tipCard width (s-u*width) * (width*width))) (2*count-1)

theorem bins_card (B:Shape) (s:ℕ) : (bins B s).card ≤ charge (table B) s:=by
  rw [bins,charge,tally_sum,card_sigma]
  apply sum_le_sum
  intro u _
  rw [card_product,card_product,band_card]
  apply Nat.mul_le_mul_left
  have hh:(square width).card=width*width:=by simp [square]
  rw [hh]
  exact Nat.mul_le_mul_right _ (tip_card _ _)

def locate97 (z:Bin) : Exp:=
  let u:=z.1
  let j:=z.2.1.1
  let a:=z.2.1.2.1
  let c:=z.2.1.2.2.1
  let t:=z.2.1.2.2.2
  let g:=z.2.2.1
  let l:=z.2.2.2
  Finsupp.equivFunOnFinite.symm ![
    q*t.2.2.2+width*a+l.1,
    q*t.2.2.1+width*c+l.2,
    q*t.2.1+width*(u-j)+g.1,
    q*t.1+width*j+g.2]

def digit (e:Exp) (i:Fin 4):ℕ:=e i%q/width
def frac (e:Exp) (i:Fin 4):ℕ:=e i%q%width
def top4 (e:Exp):Quad:=⟨e 3/q,e 2/q,e 1/q,e 0/q⟩
def slot (e:Exp):Bin:=⟨digit e 2+digit e 3,
  ⟨digit e 3,digit e 0,digit e 1,top4 e⟩,⟨frac e 2,frac e 3⟩,⟨frac e 0,frac e 1⟩⟩

theorem digit_lt (e:Exp) (i:Fin 4) :digit e i<count:=by
  change e i%2130706433/177558870<12
  omega
theorem frac_lt (e:Exp) (i:Fin 4) :frac e i<width:=Nat.mod_lt _ (by decide)
theorem expansion (e:Exp) (i:Fin 4) :
    q*(e i/q)+width*digit e i+frac e i=e i:=by
  rw [add_assoc]
  unfold digit frac
  rw [Nat.div_add_mod,Nat.div_add_mod]

theorem locate_slot (e:Exp):locate97 (slot e)=e:=by
  ext i
  fin_cases i <;> simp [locate97,slot,top4,expansion]

theorem slot_mem (B:Shape) (s:ℕ) (e:Exp) (hb:bw e ≤ B.b) (hj:jw e ≤ B.j)
    (ht:e 3 ≤ B.t) (hg:s ≤ grade e):slot e ∈ bins B s:=by
  have d0:=digit_lt e 0
  have d1:=digit_lt e 1
  have d2:=digit_lt e 2
  have d3:=digit_lt e 3
  simp only [slot,bins,band,mem_sigma,mem_range,mem_product]
  refine ⟨by omega,⟨d3,d0,d1,?_⟩,?_,?_⟩
  · rw [parcel,if_pos (by omega)]
    unfold top4
    rw [rectangle_mem]
    have h0:=expansion e 0
    have h1:=expansion e 1
    have h2:=expansion e 2
    have h3:=expansion e 3
    have hq:0<q:=by decide
    refine ⟨le_max_of_le_left ?_,?_,?_⟩
    all_goals
      apply (Nat.le_div_iff_mul_le hq).mpr
      simp only [x0,x1,x3,bw,jw,width,show q=2130706433 from rfl] at *
      omega
  · rw [tip_mem]
    refine ⟨frac_lt e 2,frac_lt e 3,?_⟩
    have hh (i:Fin 4):width*digit e i+frac e i=e i%q:=Nat.div_add_mod _ _
    have h0:=hh 2
    have h1:=hh 3
    simp only [width,grade] at *
    omega
  · simp only [square,mem_sigma,mem_range]
    exact ⟨frac_lt e 0,frac_lt e 1⟩

end
end Fro97


