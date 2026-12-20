import ProximityPrize.SubmissionLower.Packed7045Independent_a585319a11cf37b7_0Bundle000
import ProximityPrize.SubmissionLower.WiderDonorRegionSums

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace Koala7000.WiderDonor
open i4 Finset P5_8_2
open scoped BigOperators
open qxVnKgd (sum_poly_value)
private theorem lower_q (j:Jet) :Jet.q ⟨j.c,j.b,j.a-1⟩≤j.q:= by
 change j.a - 1+j.b+j.c≤j.a+j.b+j.c
 omega
private theorem fullBox_shape (m B J C:ℕ) (hm:0< m) (hc:0<C)
  (hJC:2*C≤J) (hBJ:J≤B) (hp:max N (B*(B-1))<p) :
  Rz ⟨m,B,J,C,aH1 B J C⟩:= by
 have hmem:=b8U hBJ hJC
 refine ⟨hm,hc,hJC,hBJ,hp,fun j hj=>(hmem j).mp hj,?_⟩
 intro j hj _
 obtain ⟨hq,hv,ht⟩:=(hmem j).mp hj
 exact (hmem _).mpr ⟨(lower_q j).trans hq,hv,ht⟩

theorem widerShape : Rz wider :=
 fullBox_shape 5210 7090 2291 1145 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem count_offsets (m J q v :ℕ) (hv :v≤J) :
  (∑ u∈range (m+J-q),if J≤u+v then 1 else 0)=m+v-q:= by
 rw [← Finset.sum_filter,← card_eq_sum_ones]
 have hf : ((range (m+J-q)).filter fun u=>J≤u+v)=Ico (J-v) (m+J-q) := by
  ext u
  simp only [mem_filter,mem_range,mem_Ico]
  omega
 rw [hf,Nat.card_Ico]
 omega
private theorem column_grade (s :Source) (hv : ∀ j∈s.E,j.v≤ s.J) (q:ℕ) :
   (∑ u∈range (s.m+s.J-q),(aTf s q ((u:ℤ) - s.J)).card) =
     ∑ j∈s.E,if j.q=q then s.m+j.v-q else 0:= by
 simp only [aTf,card_eq_sum_ones,Finset.sum_filter]
 rw [sum_comm]
 refine sum_congr rfl fun j hj => ?_
 by_cases hq:j.q=q
 · simp only [hq,true_and,ite_true]
   rw [← count_offsets s.m s.J q j.v (hv j hj)]
   exact sum_congr rfl fun u _=> by
     have he : (0:ℤ)≤u-(s.J:ℤ)+j.v↔s.J≤u+j.v := by omega
     simp only [he]
 · simp only [hq,false_and,ite_false,sum_const_zero]
private theorem columns_of_shape (s :Source) (h:Rz s) :
  (∑ q∈range (s.B+1),∑ u∈range (s.m+s.J-q),(aTf s q ((u:ℤ) - s.J)).card) =
    ∑ j∈s.E,(s.m+j.v-j.q) := by
 calc
  _ = ∑ q∈range (s.B+1),∑ j∈s.E,if j.q=q then s.m+j.v-q else 0 :=
    sum_congr rfl fun q _=>column_grade s (fun j hj=>(h.support j hj).2.1) q
  _ = _:= by
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hq:=mem_range.mpr (Nat.lt_succ_of_le (h.support j hj).1)
    rw [sum_eq_single_of_mem j.q hq (fun q _ hne=>ite_eq_right (Ne.symm hne)),ite_eq_left rfl]
private theorem tri_eq_sum (n:ℕ) :tri n = ∑ i∈range (n+1),i:= by
 rw [sum_range_id,tri,Nat.add_sub_cancel,mul_comm]
private theorem tri_twice (n:ℕ) :tri n*2=n*(n+1) := by
 rw [tri_eq_sum,sum_range_id_mul_two,Nat.add_sub_cancel,mul_comm]
private theorem tri_succ (n:ℕ) :tri (n+1)=tri n+n+1 := by
 rw [tri_eq_sum,sum_range_succ,← tri_eq_sum,add_assoc]
private theorem partial_triangle (n l:ℕ) :
   (∑ a∈range l,(n-a))+tri (n-l)=tri n:= by
 induction l with
 | zero=>simp
 | succ l ih =>
   rw [sum_range_succ]
   by_cases hl:l<n
   · have he :n-l=(n-(l+1))+1 := by omega
     rw [he,tri_succ] at ih
     omega
   · have he :n-(l+1)=n-l:= by omega
     simp only [he]
     omega
private theorem jets_plus_tail (m B J C delta :ℕ)
    (hBJ:J≤B) (hJC:2*C≤J) (hm:m+delta=B+1) :
    (∑ j∈aH1 B J C,(m+j.v-j.q)) +
      (∑ c∈range (C+1),∑ b∈range (J-2*c+1),tri (b+2*c-delta)) =
        ∑ c∈range (C+1),∑ _b∈range (J-2*c+1),tri (m+c) := by
  simp only [aH1,sum_sigma,Jet.q,Jet.v,Jet.a,Jet.b,Jet.c]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have ha (a :ℕ) :m+(b+2*c)-(a+b+c)=m+c-a := by omega
  have ht:b+2*c-delta=m+c-(B-(b+c)+1) := by
    have :=mem_range.mp hb
    have :=mem_range.mp hc
    omega
  simp only [ha,ht]
  exact partial_triangle (m+c) (B-(b+c)+1)
private theorem columns_plus_tail_of_shape (s :Source) (hs :Rz s)
    (delta cut cap height mult:ℕ) (balance :ℕ→ℤ) (fiber :ℕ→Finset ℕ)
    (hE :s.E=aH1 s.B s.J s.C) (hm:s.m+delta=s.B+1)
    (hcut:cut=s.B+1) (hcap:cap=s.m+s.J) (hheight:height=s.C+1)
    (hmult:mult=s.m) (hb:balance=fun (u:ℕ)=>(u:ℤ)-s.J)
    (hf :fiber=fun c=>range (s.J-2*c+1)) :
    (∑ q∈range cut,∑ u∈range (cap-q),(aTf s q (balance u)).card) +
      (∑ c∈range height,∑ b∈fiber c,tri (b+2*c-delta)) =
        ∑ c∈range height,∑ _b∈fiber c,tri (mult+c) := by
  rw [hcut,hcap,hheight,hmult,hb,hf,columns_of_shape s hs,hE]
  exact jets_plus_tail s.m s.B s.J s.C delta hs.aQV hs.index_top hm
private theorem columns_plus_tail :
    (∑ q∈range 7091,∑ u∈range (7501-q),(aTf wider q (shift u)).card) +
      (∑ c∈range 1146,∑ b∈bbW c,tri (b+2*c-1881)) =
        ∑ c∈range 1146,∑ _b∈bbW c,tri (5210+c) :=
  columns_plus_tail_of_shape wider widerShape 1881 7091 7501 1146 5210 shift bbW
    rfl rfl rfl rfl rfl rfl rfl rfl
private theorem tail_reindex (f :ℕ→ℕ) :
    (∑ c∈range 1146,∑ b∈bbW c,f (b+2*c)) =
      ∑ v∈range 2292,((v/2+1)*f v) := by
  calc
    _ = ∑ c∈range 1146,∑ v∈Ico (2*c) 2292,f v := by
      refine sum_congr rfl fun c hc => ?_
      rw [sum_Ico_eq_sum_range]
      have he :2292 - 2*c=2291 - 2*c+1 := by
        have :=mem_range.mp hc
        omega
      rw [bbW,he]
      exact sum_congr rfl fun b _=> by rw [add_comm]
    _ = ∑ c∈range 1146,∑ v∈range 2292,if 2*c≤v then f v else 0:= by
      refine sum_congr rfl fun c _ => ?_
      have hf :Ico (2*c) 2292=(range 2292).filter (fun v=>2*c≤v) := by
        ext v
        simp only [mem_Ico,mem_filter,mem_range,and_comm]
      rw [hf,Finset.sum_filter]
    _ = _:= by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      have hf : ((range 1146).filter fun c=>2*c≤v)=range (v/2+1) := by
        ext c
        simp only [mem_filter,mem_range]
        have :=mem_range.mp hv
        omega
      rw [← Finset.sum_filter,hf,sum_const,card_range,smul_eq_mul]
private theorem sum_pairs (f :ℕ→ℕ) (n:ℕ) :
   (∑ i∈range (2*n),f i) = ∑ i∈range n,(f (2*i)+f (2*i+1)) := by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,ih,
     sum_range_succ ,add_assoc]

private theorem wider_tail :
    (∑ c∈range 1146,∑ b∈bbW c,tri (b+2*c-1881))=12671702720 := by
  rw [tail_reindex (fun v=>tri (v-1881))]
  let f := fun v :ℕ=>(v/2+1)*tri (v-1881)
  change (∑ v∈range (1881+411),f v) = _
  rw [sum_range_add f 1881 411]
  have hzero : (∑ v∈range 1881,f v)=0:= by
    apply sum_eq_zero
    intro v hv
    have h:v-1881=0:= by have :=mem_range.mp hv; omega
    simp [f,h,tri]
  rw [hzero,zero_add]
  let g := fun i : ℕ => f (1881+i)
  change (∑ i∈range (2*205+1),g i)=_
  rw [sum_range_succ,sum_pairs]
  have hpair (i : ℕ) :
      (↑(g (2*i)+g (2*i+1)) : ℤ)=poly 942 3768 3770 4 i := by
    have h0:=congrArg (fun n : ℕ => (n : ℤ)) (tri_twice (2*i))
    have h1:=congrArg (fun n : ℕ => (n : ℤ)) (tri_twice (2*i+1))
    simp only [g,f,Nat.add_sub_cancel_left,
      show (1881+2*i)/2+1=941+i by omega,
      show (1881+(2*i+1))/2+1=942+i by omega]
    push_cast at h0 h1 ⊢
    unfold poly
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination ((941 : ℤ)+i)*h0 + ((942 : ℤ)+i)*h1
  have hsum := gvl 942 3768 3770 4 205
  rw [←sum_congr rfl (fun i _=>hpair i), ←Nat.cast_sum] at hsum
  have hlast : g (2*205) = 96556230 := by decide
  have he : sumFormula 942 3768 3770 4 (↑(205:ℕ) : ℤ) = 12 * 12575146490 := by decide
  rw [he] at hsum
  have hval : ∑ i ∈ range 205, (g (2*i) + g (2*i+1)) = 12575146490 :=
    Int.ofNat_inj.mp (mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0) hsum)
  rw [hval,hlast]

private theorem wider_head :
    (∑ c∈range 1146,∑ _b∈bbW c,tri (5210+c)) = 20601137916620 := by
  have hm :
      2*(↑(∑ c∈range 1146,∑ _b∈bbW c,tri (5210+c)) :ℤ) =
        ∑ c∈range 1146,((2292-2*c)*(5210+(c:ℤ))*(5211+c)) := by
    simp only [bbW,sum_const,card_range,smul_eq_mul,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have hn: (↑(2291-2*c+1) :ℤ)=2292-2*c:= by
      have :=mem_range.mp hc
      omega
    have ht:=congrArg (fun n:ℕ=>(n:ℤ)) (tri_twice (5210+c))
    push_cast at ht
    rw [Nat.cast_mul,hn,show (5211 :ℤ)+c=(5210+c)+1 by ring]
    linear_combination (2292-2*(c:ℤ))*ht
  rw [sum_poly_value (fun x=>(2292-2*x)*(5210+x)*(5211+x))
    62226218520 (-30413688) (-18550) (-2) 41202275833240 1146
    (by intro i _; unfold poly; ring) (by decide)] at hm
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (by decide : (2:ℤ)≠0) (hm.trans (by decide)))

theorem wider_columns :
   (∑ q∈range 7091,∑ u∈range (7501-q),(aTf wider q (shift u)).card) =
     20588466213900 := by
 have h:=columns_plus_tail
 rw [wider_tail,wider_head] at h
 exact Nat.add_right_cancel (h.trans (by decide : 20601137916620 = 20588466213900 + 12671702720))


private theorem summed_prefix (s : Source) (cut H cols saved cap : ℕ)
    (hH : H = s.m + s.J) (hcap : cols = cap + saved)
    (K : ℕ → ℕ → ℕ)
    (block : ∀ q ∈ range cut, ∀ (u : ℕ),
      (GU s q ((u : ℤ) - s.J)).rank + K q u ≤ (aTf s q ((u : ℤ) - s.J)).card)
    (hCols : (∑ q ∈ range cut, ∑ u ∈ range (H - q), (aTf s q ((u : ℤ) - s.J)).card) = cols)
    (hKer : saved ≤ ∑ q ∈ range cut, ∑ u ∈ range (H - q), K q u) :
    aWw s cut ≤ cap := by
  unfold aWw
  rw [← hH]
  suffices hbase : (∑ q ∈ range cut, ∑ u ∈ range (H - q), (GU s q ((u : ℤ) - s.J)).rank) +
       saved ≤ cols by
    exact Nat.le_of_add_le_add_right (hbase.trans_eq hcap)
  have h :
      (∑ q ∈ range cut, ∑ u ∈ range (H - q), ((GU s q ((u : ℤ) - s.J)).rank + K q u)) ≤
        ∑ q ∈ range cut, ∑ u ∈ range (H - q), (aTf s q ((u : ℤ) - s.J)).card :=
    sum_le_sum (fun q hq => sum_le_sum (fun u _ => block q hq u))
  simp only [sum_add_distrib] at h
  exact (Nat.add_le_add_left hKer _).trans (h.trans_eq hCols)

theorem wider_prefix : aWw wider 7091 ≤ 11723735326752 := by
  have all_bounds (q : ℕ) (hq : q ∈ range 7091) (u : ℕ) :
      (GU wider q (shift u)).rank + kernelFloor q u (pick q u) ≤
        (aTf wider q (shift u)).card := by
    have hk : kernelFloor q u (pick q u) ≤ Module.finrank (ZMod i4.p) (planeSpace (activeDegree q) (flags q u)) := by
      unfold kernelFloor
      split
      · rename_i h
        exact (qNtJgmd.proof _ _).trans (qZtSHva.proof _ _ _ h)
      · exact Nat.zero_le _
    exact (Nat.add_le_add_left hk _).trans (rank_plus_dimensions (Nat.lt_succ_iff.mp (mem_range.mp hq)))
  exact summed_prefix wider 7091 7501 20588466213900 8864730887148 11723735326752
    rfl (by decide) (fun q u => kernelFloor q u (pick q u)) all_bounds
    wider_columns RegionSums.kernel_floor_sum

end Koala7000.WiderDonor
