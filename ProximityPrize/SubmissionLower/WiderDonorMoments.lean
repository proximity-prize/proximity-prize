import ProximityPrize.SubmissionLower.WiderDonorKernel

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
namespace Koala7000.WiderDonor
open i4 Finset P5_8_2
open scoped BigOperators
def bbW (c:ℕ) :=range (2287 - 2*c+1)
def len (b c:ℕ) :=7100-(b+c)+1
theorem cast_len {b c:ℕ} (hc:c∈range 1144) (hb:b∈bbW c) :
  (len b c:ℤ)=7101 - b - c:= by
 have hc' := mem_range.mp hc
 have hb' := mem_range.mp hb
 change b<2287 - 2*c+1 at hb'
 unfold len
 omega
private def boxSum (f :ℤ→ℤ→ℤ) :ℤ :=
 ∑ c∈range 1144,∑ b∈bbW c,f b c
private theorem card_box : (wider.E.card:ℤ)=boxSum (fun b c=>7101-b-c) := by
 simp only [wider,aH1,card_sigma,card_range,Nat.cast_sum,boxSum]
 exact sum_congr rfl fun c hc=>sum_congr rfl fun b hb=>cast_len hc hb
private theorem twice_grade {b c:ℕ} (hc:c∈range 1144) (hb:b∈bbW c) :
  2*(∑ a∈range (len b c),(a+b+c))=len b c*(7100+b+c) := by
 have hc' := mem_range.mp hc
 have hb' : b<2287 - 2*c+1 :=mem_range.mp hb
 have hl:len b c - 1+(b+c)=7100 := by
  unfold len
  omega
 calc
  _=(∑ a∈range (len b c),a)*2+len b c*(2*(b+c)) := by
    simp only [add_assoc,sum_add_distrib,sum_const,card_range,smul_eq_mul]
    ring
  _=len b c*(len b c - 1+(b+c))+len b c*(b+c) := by
    rw [sum_range_id_mul_two]
    ring
  _ = _:= by rw [hl]; ring
private theorem grade_box :
  (2 :ℤ) * ↑(∑ j∈wider.E,j.q)=boxSum (fun b c=>(7101-b-c)*(7100+b+c)) := by
 simp only [wider,aH1,sum_sigma,Jet.q,Jet.a,Jet.b,Jet.c,Nat.cast_sum,boxSum]
 rw [mul_sum]
 refine sum_congr rfl fun c hc => ?_
 rw [mul_sum]
 refine sum_congr rfl fun b hb => ?_
 have h:=congrArg (fun n:ℕ=>(n:ℤ)) (twice_grade hc hb)
 push_cast at h
 rw [cast_len hc hb] at h
 simpa only [Nat.cast_add,len] using h
private theorem index_box :
  (↑(∑ j∈wider.E,j.v) :ℤ)=boxSum (fun b c=>(7101-b-c)*(b+2*c)) := by
 simp only [wider,aH1,sum_sigma,Jet.v,Jet.b,Jet.c,sum_const,card_range,
  smul_eq_mul,Nat.cast_sum,Nat.cast_mul,boxSum]
 refine sum_congr rfl fun c hc=>sum_congr rfl fun b hb => ?_
 rw [show (↑(7100-(b+c)+1) :ℤ)=7101-b-c from cast_len hc hb]
 push_cast
 rfl
private theorem box_value (f :ℤ→ℤ→ℤ) (a b c:ℤ→ℤ)
   (r s t u value :ℤ)
   (hcoeff : ∀ x y,f x y=poly (a y) (b y) (c y) 0 x)
   (hrow : ∀ y,sumFormula (a y) (b y) (c y) 0 (2288-2*y)=poly r s t u y)
   (hend:sumFormula r s t u 1144=144*value) :boxSum f=value := by
 have hs :12*boxSum f = ∑ y∈range 1144,poly r s t u y := by
   unfold boxSum
   rw [mul_sum]
   refine sum_congr rfl fun y hy => ?_
   have hn: (↑(2287-2*y+1) :ℤ)=2288-2*y := by
     have :=mem_range.mp hy
     omega
   simp only [bbW,hcoeff]
   rw [gvl,hn]
   exact hrow _
 have h:=gvl r s t u 1144
 change 12*(∑ y∈range 1144,poly r s t u y)=sumFormula r s t u 1144 at h
 rw [← hs,hend] at h
 omega
private theorem card_value :boxSum (fun b c=>7101-b-c)=7803610100 := by
 apply box_value _ (fun y=>7101-y) (fun _ => -1) (fun _=>0)
   163569120 (-142980) 0 0
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem grade_value :
   boxSum (fun b c=>(7101-b-c)*(7100+b+c))=64043095699440:= by
 apply box_value _ (fun y=>7101*7100+y-y^2) (fun y=>1-2*y) (fun _ => -1)
   1336404491136 (-1147245968) (-27456) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem index_value :
   boxSum (fun b c=>(7101-b-c)*(b+2*c))=11610639437540:= by
 apply box_value _ (fun y=>(7101-y)*2*y) (fun y=>7101-3*y) (fun _ => -1)
   175063739136 31481152 (-170436) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
theorem wider_moments:P5_8.Moments wider 7803610100 32021547849720 11610639437540:= by
 have ht:=card_box.trans card_value
 have hs :=grade_box.trans grade_value
 have hv :=index_box.trans index_value
 exact ⟨by omega,by omega,by omega⟩
end Koala7000.WiderDonor
