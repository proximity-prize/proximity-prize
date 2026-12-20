import ProximityPrize.SubmissionLower.WiderDonorKernel

section BundlePiece0

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
namespace Koala7000.WiderDonor
open i4 Finset P5_8_2
open scoped BigOperators
def bbW (c:ℕ) :=range (2291 - 2*c+1)
def len (b c:ℕ) :=7090-(b+c)+1
theorem cast_len {b c:ℕ} (hc:c∈range 1146) (hb:b∈bbW c) :
  (len b c:ℤ)=7091 - b - c:= by
 have hc' := mem_range.mp hc
 have hb' := mem_range.mp hb
 change b<2291 - 2*c+1 at hb'
 unfold len
 omega
private def boxSum (f :ℤ→ℤ→ℤ) :ℤ :=
 ∑ c∈range 1146,∑ b∈bbW c,f b c
private theorem card_box : (wider.E.card:ℤ)=boxSum (fun b c=>7091-b-c) := by
 simp only [wider,aH1,card_sigma,card_range,Nat.cast_sum,boxSum]
 exact sum_congr rfl fun c hc=>sum_congr rfl fun b hb=>cast_len hc hb
private theorem twice_grade {b c:ℕ} (hc:c∈range 1146) (hb:b∈bbW c) :
  2*(∑ a∈range (len b c),(a+b+c))=len b c*(7090+b+c) := by
 have hc' := mem_range.mp hc
 have hb' : b<2291 - 2*c+1 :=mem_range.mp hb
 have hl:len b c - 1+(b+c)=7090 := by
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
  (2 :ℤ) * ↑(∑ j∈wider.E,j.q)=boxSum (fun b c=>(7091-b-c)*(7090+b+c)) := by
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
  (↑(∑ j∈wider.E,j.v) :ℤ)=boxSum (fun b c=>(7091-b-c)*(b+2*c)) := by
 simp only [wider,aH1,sum_sigma,Jet.v,Jet.b,Jet.c,sum_const,card_range,
  smul_eq_mul,Nat.cast_sum,Nat.cast_mul,boxSum]
 refine sum_congr rfl fun c hc=>sum_congr rfl fun b hb => ?_
 rw [show (↑(7090-(b+c)+1) :ℤ)=7091-b-c from cast_len hc hb]
 push_cast
 rfl
private theorem box_value (f :ℤ→ℤ→ℤ) (a b c:ℤ→ℤ)
   (r s t u value :ℤ)
   (hcoeff : ∀ x y,f x y=poly (a y) (b y) (c y) 0 x)
   (hrow : ∀ y,sumFormula (a y) (b y) (c y) 0 (2292-2*y)=poly r s t u y)
   (hend:sumFormula r s t u 1146=144*value) :boxSum f=value := by
 have hs :12*boxSum f = ∑ y∈range 1146,poly r s t u y := by
   unfold boxSum
   rw [mul_sum]
   refine sum_congr rfl fun y hy => ?_
   have hn: (↑(2291-2*y+1) :ℤ)=2292-2*y := by
     have :=mem_range.mp hy
     omega
   simp only [bbW,hcoeff]
   rw [gvl,hn]
   exact hrow _
 have h:=gvl r s t u 1146
 change 12*(∑ y∈range 1146,poly r s t u y)=sumFormula r s t u 1146 at h
 rw [← hs,hend] at h
 omega
private theorem card_value :boxSum (fun b c=>7091-b-c)=7815133821 := by
 apply box_value _ (fun y=>7091-y) (fun _ => -1) (fun _=>0)
   163525032 (-142692) 0 0
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem grade_value :
   boxSum (fun b c=>(7091-b-c)*(7090+b+c))=64073566300810:= by
 apply box_value _ (fun y=>7091*7090+y-y^2) (fun y=>1-2*y) (fun _ => -1)
   1334669922240 (-1143620384) (-27504) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem index_value :
   boxSum (fun b c=>(7091-b-c)*(b+2*c))=11647043584935:= by
 apply box_value _ (fun y=>(7091-y)*2*y) (fun y=>7091-3*y) (fun _ => -1)
   175277445360 31590928 (-170196) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
theorem wider_moments:P5_8.Moments wider 7815133821 32036783150405 11647043584935:= by
 have ht:=card_box.trans card_value
 have hs :=grade_box.trans grade_value
 have hv :=index_box.trans index_value
 exact ⟨by omega,by omega,by omega⟩
end Koala7000.WiderDonor

end BundlePiece0

section BundlePiece1

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! The seven disjoint regions of the wider donor rank certificate. -/
namespace Koala7000.WiderDonor
open P5_8_2 Finset
open scoped BigOperators
open qxVnKgd (T H twice_T H_nonpos)

def P (u:ℕ) :ℤ:=2291-(u:ℤ)
def O (q u:ℕ) :ℤ:=7501-(q:ℤ)-u
def A (p o:ℤ) :ℤ:=max 0 (2*p+o-4583)
def low (q d o:ℤ) :ℤ:=T (d+1)-(max 0 (q-1145))^2 - H o
def high (p o a c:ℤ) :ℤ :=
 let n:=1146-a-c
 n*(n+1) - H (p-2*a-c) - H (o-a-2*c)
def line (e :ℕ) :Multiplicities := ![0,0,0,0,e,0]
def pair (a c:ℕ) :Multiplicities := ![a,0,0,a,0,c]
def pick (q u:ℕ) :Multiplicities :=
 if q<2291 then line (O q u - q).toNat
 else pair (A (P u) (O q u)).toNat (A (O q u) (P u)).toNat
abbrev Cell:=Σ _:ℤ,ℤ
def region (i:Fin 7) :Finset Cell :=
 match i.val with
 | 0=>(Icc 0 2290).sigma fun q=>Icc 1 q
 | 1=>(Icc 0 2290).sigma fun q=>Icc (max 0 (2*q-2291)) (q-1)
 | 2=>(Icc 1 2291).sigma fun o=>Icc (o-2919) 0
 | 3=>(Icc 1 2154).sigma fun p=>Icc (max 1 (p-1880)) (min (4583-2*p) ((4583-p)/2))
 | 4=>(Icc 1528 2291).sigma fun p=>Icc (max (4584-2*p) (p-1880)) ((4583-p)/2)
 | 5=>(Icc 1528 2291).sigma fun p=>Icc (4584-2*p) ((4583-p)/2)
 | _=>(Icc 3056 3437).sigma fun s=>Icc (4584-s) (2*s-4584)
def score (i:Fin 7) (x :Cell) :ℤ :=
 let p:=x.1
 let o:=x.2
 match i.val with
 | 0=>low p p o
 | 1=>low p o o
 | 2=>1314462 - H p
 | 3=>high p o 0 0
 | 4 | 5=>high p o (2*p+o-4583) 0
 | _=>(3437-p)*(3438-p)
def kernelFloor (q u : ℕ) (multiplicities : Multiplicities) : ℕ :=
  if cost multiplicities ≤ activeDegree q then
    expected (activeDegree q - cost multiplicities) (wD (flags q u) multiplicities)
  else 0
private theorem col_half (v w:ℤ) (hv :v≤0) : (yC (v,w) :ℤ)=H w:= by
 by_cases hw:0≤w
 · have hu:max 0 (max v ((w+1)/2))=(w+1)/2 := by omega
   have hr :max ((w+1)/2) w-(w+1)/2=w/2 := by omega
   change (↑(tri (max 0 (max v ((w+1)/2))).toNat +
    tri (max (max 0 (max v ((w+1)/2))) w - max 0 (max v ((w+1)/2))).toNat) :ℤ)=H w
   rw [hu,hr]
   simp [H,T]
 · have hu:max 0 (max v ((w+1)/2))=0:= by omega
   have hw' : max 0 w=0:= by omega
   rw [H_nonpos (by omega :w≤0)]
   change (↑(tri (max 0 (max v ((w+1)/2))).toNat +
    tri (max (max 0 (max v ((w+1)/2))) w - max 0 (max v ((w+1)/2))).toNat) :ℤ)=0
   simp [hu,hw',tri]
private theorem col_square (r :ℤ) : (yC (r,2*r-1) :ℤ)=(max 0 r)^2 := by
 have hu:max 0 (max r ((2*r-1+1)/2))=max 0 r := by omega
 change (↑(tri (max 0 (max r ((2*r-1+1)/2))).toNat +
   tri (max (max 0 (max r ((2*r-1+1)/2))) (2*r-1) -
     max 0 (max r ((2*r-1+1)/2))).toNat) :ℤ)= _
 rw [hu]
 by_cases h:1≤ r
 · rw [max_eq_right (by omega :0≤ r)]
   have h' : max r (2*r-1)-r=r-1 := by omega
   rw [h',Nat.cast_add]
   change T r+T (r-1)= _
   have h₁:=twice_T (by omega :0≤ r)
   have h₂:=twice_T (by omega :0≤ r-1)
   apply mul_left_cancel₀  (by decide : (2:ℤ)≠0)
   linear_combination h₁+h₂
 · have hr :max 0 r=0:= by omega
   have hr' : max 0 (2*r-1)=0:= by omega
   simp [hr,hr',tri]
private theorem exp_le (d:ℕ) (flags :Flags) :
   T ((d:ℤ)+1)-(yC (flags 0)+(yC (flags 1) :ℤ)+yC (flags 2))
     ≤ (expected d flags :ℤ) := by
 simp only [T,expected]
 have ht: ((d:ℤ)+1).toNat=d+1 := by omega
 rw [ht]
 omega
theorem low_le {q u:ℕ} {e :ℤ} (hq:q<2291)
   (hp:P u≤0) (he :0≤e) (heq :e≤q) :
   low q ((q:ℤ)-e) (O q u-2*e)≤(kernelFloor q u (line e.toNat) :ℤ) := by
 have hd:activeDegree q=q:=min_eq_left hq.le
 have hc:cost (line e.toNat)=e.toNat := by
   simp [cost,line,yE,Fin.sum_univ_succ]
 have hcost:cost (line e.toNat)≤activeDegree q:= by rw [hd,hc]; omega
 unfold kernelFloor
 rw [ite_eq_left hcost]
 have h:=exp_le (activeDegree q - cost (line e.toNat)) (wD (flags q u) (line e.toNat))
 have h0:wD (flags q u) (line e.toNat) 0=(0,P u) := by
   simp [wD,flags ,P,shift,line,factorFlags,Fin.sum_univ_succ]
 have h1 :wD (flags q u) (line e.toNat) 1 =
     ((q:ℤ)-1145,2*((q:ℤ)-1145)-1) := by
   simp [wD,flags ,line,factorFlags,Fin.sum_univ_succ,hd]
   omega
 have h2 :wD (flags q u) (line e.toNat) 2=(-e,O q u-2*e) := by
   simp [wD,flags ,O,shift,line,factorFlags,Fin.sum_univ_succ,Int.toNat_of_nonneg he]
   ring
 have he' : (↑(activeDegree q - cost (line e.toNat)) :ℤ)=q-e := by rw [hd,hc]; omega
 rw [he',h0,h1,h2,col_half 0 _ (le_refl _),H_nonpos hp,col_square,
   col_half _ _ (by omega : -e≤0),zero_add] at h
 simpa only [low,sub_sub] using h
theorem high_le {q u:ℕ} {a c:ℤ} (hq:2291≤q)
   (ha :0≤a) (hc:0≤ c) (hn:a+c≤1145) :
   high (P u) (O q u) a c≤(kernelFloor q u (pair a.toNat c.toNat) :ℤ) := by
 have hd:activeDegree q=2291:=min_eq_right hq
 have hcost' : cost (pair a.toNat c.toNat)=a.toNat+a.toNat+c.toNat*2 := by
   simp [cost,pair,yE,Fin.sum_univ_succ]
   omega
 have hcost:cost (pair a.toNat c.toNat)≤activeDegree q:= by rw [hd,hcost']; omega
 unfold kernelFloor
 rw [ite_eq_left hcost]
 have h:=exp_le (activeDegree q - cost (pair a.toNat c.toNat))
   (wD (flags q u) (pair a.toNat c.toNat))
 have h0:wD (flags q u) (pair a.toNat c.toNat) 0 =
     (-a-c,P u-2*a-c) := by
   simp [wD,flags ,P,shift,pair,factorFlags,Fin.sum_univ_succ,
     Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hc]
   constructor <;> ring
 have h1 :wD (flags q u) (pair a.toNat c.toNat) 1 =
     (1146-a-c,2*(1146-a-c)-1) := by
   simp [wD,flags ,pair,factorFlags,Fin.sum_univ_succ,hd,
     Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hc]
   constructor <;> ring
 have h2 :wD (flags q u) (pair a.toNat c.toNat) 2 =
     (-a-c,O q u-a-2*c) := by
   simp [wD,flags ,O,shift,pair,factorFlags,Fin.sum_univ_succ,
     Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hc]
   constructor <;> ring
 let n:ℤ:=1146-a-c
 have hn' : 1≤n:= by dsimp [n]; omega
 have hd' : (↑(activeDegree q - cost (pair a.toNat c.toNat)) :ℤ)+1=2*n:= by
   rw [hd,hcost']; dsimp [n]; omega
 have ht:T (2*n)=n*(2*n+1) := by
   have h' := twice_T (by omega :0≤2*n)
   apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
   linear_combination h'
 rw [hd',ht,h0,h1,h2,col_square,col_half _ _ (by omega : -a-c≤0),
   col_half _ _ (by omega : -a-c≤0)] at h
 change n*(n+1) - H (P u-2*a-c) - H (O q u-a-2*c)≤_
 rw [max_eq_right (by omega :0≤n)] at h
 convert h using 1
 ring
theorem high_swap (p o a c:ℤ) :high p o a c=high o p c a := by
 unfold high
 rw [show o-2*c-a=o-a-2*c by ring,show p-c-2*a=p-2*a-c by ring]
 ring
theorem high_both {s p:ℤ} (hs :s≤3437) :
  high p (s-p) (2*p+(s-p)-4583) (2*(s-p)+p-4583)=(3437-s)*(3438-s) := by
 let k :ℤ:=3437-s
 unfold high
 have h1 :p-2*(2*p+(s-p)-4583)-(2*(s-p)+p-4583)=4*k+1 := by dsimp [k]; ring
 have h2 :s-p-(2*p+(s-p)-4583)-2*(2*(s-p)+p-4583)=4*k+1 := by dsimp [k]; ring
 rw [h1,h2]
 have hH :H (4*k+1)=(2*k+1)^2 := by
  unfold H
  rw [show (4*k+1+1)/2=2*k+1 by omega,show (4*k+1)/2=2*k by omega]
  have hl:=twice_T (by dsimp [k]; omega :0≤2*k+1)
  have hr :=twice_T (by dsimp [k]; omega :0≤2*k)
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination hl+hr
 rw [hH]
 dsimp [k]
 ring
abbrev Block :=Σ _:ℕ,ℕ
private def qO (i:Fin 7) (x :Cell) :ℤ×ℤ :=
 let p:=x.1
 let o:=x.2
 match i.val with
 | 0=>(p,o)
 | 1=>(p,2*p-o)
 | 2 | 5=>(5210+o-p,p)
 | 3 | 4=>(5210+p-o,o)
 | _=>(5210+2*o-p,p-o)
private def tag (q o:ℤ) :ℕ :=
 let p:=q+o-5210
 if q<2291 then (if o≤q then 0 else 1)
 else if p≤0 then 2
 else if 2*p+o≤4583 then (if p+2*o≤4583 then 3 else 5)
 else (if p+2*o≤4583 then 4 else 6)
private def inverse (i:Fin 7) (q o:ℤ) :Cell :=
 let p:=q+o-5210
 match i.val with
 | 0=>⟨q,o⟩
 | 1=>⟨q,2*q-o⟩
 | 2 | 5=>⟨o,p⟩
 | 3 | 4=>⟨p,o⟩
 | _=>⟨p+o,p⟩
private theorem DN (i:Fin 7) (x :Cell) (hx :x∈region i) :
  let q:=(qO i x).1
  let o:=(qO i x).2
  0≤q∧q≤7090∧1≤o∧o≤7501-q ∧
    tag q o=i.val∧inverse i q o=x := by
 obtain ⟨p,o⟩:=x
 fin_cases i <;>
  simp only [region,mem_sigma,mem_Icc] at hx <;>
  simp [qO,tag,inverse,Sigma.mk.injEq] <;>
  (obtain ⟨⟨_,_⟩,_,_⟩:=hx
   repeat' first | split | constructor
   all_goals omega)
private def blockOf (q o:ℤ) :Block :=⟨q.toNat,(7501-q-o).toNat⟩
private theorem blockOf_coords {q o:ℤ} (hq:0≤q) (hu:o≤7501-q) :
  ((blockOf q o).1 :ℤ)=q∧P (blockOf q o).2=q+o-5210 ∧
    O (blockOf q o).1 (blockOf q o).2=o:= by
 simp only [blockOf,P,O,Int.toNat_of_nonneg hq,
  Int.toNat_of_nonneg (by omega :0≤7501-q-o),true_and]
 constructor <;> omega
private def value (b:Block) :ℤ:=kernelFloor b.1 b.2 (pick b.1 b.2)
private theorem lowAt {q o:ℤ} (hq:0≤q) (hq' : q<2291)
  (ho:o≤7501-q) (hp:q+o≤5210) (he :max 0 (o-q)≤q) :
  let e :=max 0 (o-q)
  low q (q-e) (o-2*e)≤value (blockOf q o) := by
 obtain ⟨hq₁,hp₁,ho₁⟩:=blockOf_coords hq ho
 have hsmall: (blockOf q o).1<2291:= by omega
 have hh: ((o-q).toNat :ℤ)=max 0 (o-q) := by omega
 have h:=low_le (u:=(blockOf q o).2) (e :=((o-q).toNat :ℤ))
  hsmall (by omega) (by omega) (by omega)
 simp only [Int.toNat_natCast] at h
 rw [hq₁,ho₁,hh] at h
 simpa only [value,pick,ite_eq_left hsmall,ho₁,hq₁] using h
private theorem highAt {p o:ℤ} (hq:2291≤5210+p-o) (hp:p≤2291)
  (hn:A p o+A o p≤1145) :
  high p o (A p o) (A o p)≤value (blockOf (5210+p-o) o) := by
 obtain ⟨hq₁,hp₁,ho₁⟩:=blockOf_coords (by omega :0≤5210+p-o)
  (by omega :o≤7501-(5210+p-o))
 have hp₂:P (blockOf (5210+p-o) o).2=p:= by omega
 have hlarge :2291≤(blockOf (5210+p-o) o).1 := by omega
 have h:=high_le (u:=(blockOf (5210+p-o) o).2) hlarge
  (le_max_left _ _:0≤A p o) (le_max_left _ _:0≤A o p) hn
 rw [hp₂,ho₁] at h
 simpa only [value,pick,ite_eq_right (not_lt_of_ge hlarge),ho₁,hp₂,A] using h
private theorem score_le (i:Fin 7) (x :Cell) (hx :x∈region i) :
   score i x≤value (blockOf (qO i x).1 (qO i x).2) := by
 obtain ⟨p,o⟩:=x
 fin_cases i <;> simp only [region,mem_sigma,mem_Icc] at hx <;>
   (obtain ⟨⟨hp₁,hp₂⟩,ho₁,ho₂⟩:=hx) <;> dsimp [score ,qO]
 · have h:=lowAt (q:=p) (o:=o) (by omega) (by omega) (by omega) (by omega) (by omega)
   simpa only [max_eq_left  (by omega :o-p≤0),sub_zero,mul_zero] using h
 · have h:=lowAt (q:=p) (o:=2*p-o) (by omega) (by omega) (by omega) (by omega) (by omega)
   rw [max_eq_right (by omega :0≤2*p-o-p)] at h
   dsimp only at h
   rwa [show p-(2*p-o-p)=o by ring,show 2*p-o-2*(2*p-o-p)=o by ring] at h
 · have h₁:A o p=0:=max_eq_left (by omega)
   have h₂:A p o=0:=max_eq_left  (by omega)
   have h:=highAt (p:=o) (o:=p) (by omega) (by omega) (by omega)
   simpa [h₁,h₂,high,H_nonpos ho₂] using h
 · have h₁:A p o=0:=max_eq_left (by omega)
   have h₂:A o p=0:=max_eq_left  (by omega)
   have h:=highAt (p:=p) (o:=o) (by omega) (by omega) (by omega)
   simpa only [h₁,h₂] using h
 · have h₁:A p o=2*p+o-4583:=max_eq_right (by omega)
   have h₂:A o p=0:=max_eq_left  (by omega)
   have h:=highAt (p:=p) (o:=o) (by omega) (by omega) (by omega)
   simpa only [h₁,h₂] using h
 · have h₁:A p o=2*p+o-4583:=max_eq_right (by omega)
   have h₂:A o p=0:=max_eq_left  (by omega)
   have h:=highAt (p:=o) (o:=p) (by omega) (by omega) (by omega)
   change high p o (2*p+o-4583) 0≤value (blockOf (5210+o-p) p)
   rwa [high_swap o p,h₁,h₂] at h
 · have h₁:A o (p-o)=2*o+(p-o)-4583:=max_eq_right (by omega)
   have h₂:A (p-o) o=2*(p-o)+o-4583:=max_eq_right (by omega)
   have h:=highAt (p:=o) (o:=p-o) (by omega) (by omega) (by omega)
   rw [h₁,h₂,high_both hp₂,show 5210+o-(p-o)=5210+2*o-p by ring] at h
   exact h
private def embed (i:Fin 7) (x :Cell) :Block :=
 blockOf (qO i x).1 (qO i x).2
private theorem embed_inj (i j:Fin 7) (x y :Cell) (hi:x∈region i) (hj:y∈region j)
  (h:embed i x=embed j y) : (⟨i,x⟩:Σ _:Fin 7,Cell)=⟨j,y⟩:= by
 obtain ⟨hi₁,_,_,hi₄,hi₅,hi₆⟩:=DN i x hi
 obtain ⟨hj₁,_,_,hj₄,hj₅,hj₆⟩:=DN j y hj
 have hx :=blockOf_coords hi₁ hi₄
 have hy :=blockOf_coords hj₁ hj₄
 change blockOf (qO i x).1 (qO i x).2=blockOf (qO j y).1 (qO j y).2 at h
 have hq:=hx.1.symm.trans ((congrArg (fun b:Block=>(b.1 :ℤ)) h).trans hy.1)
 have ho:=hx.2.2.symm.trans ((congrArg (fun b:Block=>O b.1 b.2) h).trans hy.2.2)
 rw [hq,ho,hj₅] at hi₅
 have hij:i=j:=Fin.ext hi₅.symm
 subst j
 rw [hq,ho,hj₆] at hi₆
 subst y
 rfl
private theorem join {ι α β:Type} [DecidableEq β] (s :Finset ι)
   (Ax :ι→Finset α) (t:Finset β) (e :ι→α→β) (f :ι→α→ℤ) (g:β→ℤ)
   (hi : ∀ i j x y,x∈Ax i→y∈Ax j→e i x=e j y →
     (⟨i,x⟩:Σ _:ι,α)=⟨j,y⟩)
   (hm : ∀ i x,x∈Ax i→e i x∈t)
   (hf : ∀ i x,x∈Ax i→f i x≤g (e i x)) (hg : ∀ b,0≤g b) :
   (∑ i∈s,∑ x∈Ax i,f i x) ≤ ∑ b∈t,g b:= by
 rw [sum_sigma']
 let loc: (Σ _:ι,α)→β:= fun x=>e x.1 x.2
 apply sum_le_sum_of_injOn (g:=g) loc
 · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
   exact hi i j x y (mem_sigma.mp hx).2 (mem_sigma.mp hy).2 h
 · intro b hb
   obtain ⟨⟨i,x⟩,hx,rfl⟩:=mem_image.mp hb
   exact hm i x (mem_sigma.mp hx).2
 · rintro ⟨i,x⟩ hx
   exact hf i x (mem_sigma.mp hx).2
 · intro b _ _
   exact hg b
private theorem embed_bounds (i:Fin 7) (x :Cell) (hx :x∈region i) :
  (embed i x).1<7091∧(embed i x).2<7501-(embed i x).1 := by
 simp only [embed,blockOf]
 obtain ⟨hq₁,hq₂,ho₁,ho₂,_,_⟩:=DN i x hx
 constructor <;> omega
private theorem region_le_of_bounds (Q U:ℕ)
    (hm : ∀ i x,x∈region i→(embed i x).1<Q∧(embed i x).2<U-(embed i x).1) :
    (∑ i:Fin 7,∑ x∈region i,score i x) ≤
        (↑(∑ q∈range Q,∑ u∈range (U-q),kernelFloor q u (pick q u)) :ℤ) := by
  let t:Finset Block :=(range Q).sigma (fun q=>range (U-q))
  have hmem (i) (x) (hx :x∈region i) :embed i x∈t:= by
    simpa only [t,mem_sigma,mem_range] using hm i x hx
  have hb:=join (ι:=Fin 7) (α:=Cell) (β:=Block)
    univ region t embed score value embed_inj hmem score_le
    (fun _=>Int.natCast_nonneg _)
  simpa only [t,sum_sigma,value,Nat.cast_sum] using hb
theorem region_le :
    (∑ i:Fin 7,∑ x∈region i,score i x) ≤
        (↑(∑ q∈range 7091,∑ u∈range (7501-q),kernelFloor q u (pick q u)) :ℤ) :=
  region_le_of_bounds 7091 7501 embed_bounds
end Koala7000.WiderDonor

end BundlePiece1
