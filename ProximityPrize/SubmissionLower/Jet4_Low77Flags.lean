import ProximityPrize.SubmissionLower.Jet4_Low77Frobenius
import ProximityPrize.SubmissionLower.Jet4_Low77Marks
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase24k

set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Koala6977.Low.BandCount
open Finset
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp gradeWeight oldWeight cumulativeColumns mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns capped_card mem_cappedColumns)
open Koala6978.Jet4.Subcase2bCertBase (cappedNatPure cappedNatPure_eq exact4dO1_8000)
open Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000 cap24000 cap24000_antitone)

def below (f : Nat → Nat) (h : Nat) := if h = 0 then 0 else f (h-1)
def spanPrice (d j l h : Nat) := below (cappedNatPure d j) h - below (cappedNatPure d j) l
noncomputable def boxBelow (b j h : Nat) := below (ambCount24000 b j) h
noncomputable def core (b j : Nat) := jetColumns24000.filter (fun m => m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j)
theorem boxBelow_eq (b j h : Nat) :
    boxBelow b j h = ((core b j).filter (fun n => n 3 < h)).card := by
  cases h with
  | zero => simp [boxBelow,below]
  | succ h =>
    simp only [boxBelow,below,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,ambCount24000,core]
    congr 1;ext m; simp only [mem_filter,fitsBox24000,decide_eq_true_eq,Nat.lt_succ_iff]; tauto

private theorem capBelow_eq (d j h : Nat) :
    below (cappedNatPure d j) h = ((cumulativeColumns d j).filter (fun n => n 3 < h)).card := by
  cases h with
  | zero => simp [below]
  | succ h =>
    rw [below,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,cappedNatPure_eq,← capped_card K1_13_2_2_2.proof]
    simp only [Int.toNat_natCast]
    congr 1;ext m
    rw [mem_cappedColumns,mem_filter]
    exact and_congr_right fun _ => by omega

theorem sub_filter {α : Type*} (s : Finset α) (d : α → Nat) {l h : Nat} (hlh : l ≤ h) :
    (s.filter (fun i => d i < h)).card - (s.filter (fun i => d i < l)).card =
    (s.filter (fun i => l ≤ d i ∧ d i < h)).card := by
  classical
  let lo := s.filter (fun i => d i < l)
  let hi := s.filter (fun i => d i < h)
  have hs : lo ⊆ hi := fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le hlh⟩
  change hi.card-lo.card = _
  rw [← card_sdiff_of_subset hs]
  congr 1; ext x; simp [hi,lo]; tauto

theorem span_mono (j l h : Nat) (hlh : l ≤ h) : Monotone (fun d => spanPrice d j l h) := by
  intro a b hab
  simp only [spanPrice,capBelow_eq,sub_filter _ _ hlh]
  let shift : JetExp → JetExp := fun n => n+Finsupp.single (0:Fin 4) (b-a)
  apply card_le_card_of_injOn shift _ (fun x _ y _ hxy => add_right_cancel hxy)
  intro e he
  simp only [mem_coe,mem_filter,mem_cumulativeColumns] at he ⊢
  obtain ⟨⟨hg,ho⟩,hl,hh⟩ := he
  have hgw : ((shift e).weight gradeWeight : ℤ) = (e.weight gradeWeight : ℤ) + (b-a : ℕ) := by
    simp only [shift,map_add,Finsupp.weight_single,gradeWeight,smul_eq_mul,mul_one,Nat.cast_add]
  have how : ((shift e).weight oldWeight : ℤ) = (e.weight oldWeight : ℤ) := by
    have h0 : oldWeight (0 : Fin 4) = 0 := rfl
    simp only [shift,map_add,Finsupp.weight_single,h0,smul_eq_mul,mul_zero,add_zero]
  have ht : (shift e) 3 = e 3 := by simp [shift,Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  exact ⟨⟨by rw [hgw,hg]; omega,how.trans_le ho⟩,ht ▸ hl,ht ▸ hh⟩

theorem sum_boxBelow (b j h : Nat) (hb : b ≤ 32160) (hj : j ≤ 13920) (hh : h ≤ 4321) :
    boxBelow b j h = ∑ q ∈ range (b+1), below (cappedNatPure (min q (cap24000 q)) j) h := by
  cases h with
  | zero => simp [boxBelow,below]
  | succ h =>
    simp only [boxBelow,below,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    have hN := ambCount24000_eq_sum b j h hb hj (by omega)
    zify
    rw [hN]
    apply sum_congr rfl
    intro q _
    rw [cappedNatPure_eq,← capped_card K1_13_2_2_2.proof]
    simp

theorem sum_boxSpan (b j l h : Nat) (hb : b ≤ 32160) (hj : j ≤ 13920) (hlh : l ≤ h) (hh : h ≤ 4321) :
    boxBelow b j h - boxBelow b j l =
    ∑ q ∈ range (b+1), spanPrice (min q (cap24000 q)) j l h := by
  rw [sum_boxBelow _ _ _ hb hj hh,sum_boxBelow _ _ _ hb hj (by omega)]
  unfold spanPrice
  rw [← sum_tsub_distrib]
  intro q _
  rw [capBelow_eq,capBelow_eq]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le hlh⟩
private theorem riemann_blocks_sum_antitone_lb (f : ℕ → ℕ) (hf : Antitone f) (q2 B nblk : ℕ)
    (hn : 0 < nblk) (hB : q2 ≤ B) :
    (List.range nblk).foldl (fun acc i =>
        let prev := q2 + ((B - q2) * i) / nblk
        let cur := q2 + ((B - q2) * (i + 1)) / nblk
        acc + (cur - prev) * f cur) 0 ≤
      ∑ q ∈ Finset.Ioc q2 B, f q := by
  have hfold : ∀ k ≤ nblk,
      (List.range k).foldl (fun acc i =>
          let prev := q2 + ((B - q2) * i) / nblk
          let cur := q2 + ((B - q2) * (i + 1)) / nblk
          acc + (cur - prev) * f cur) 0 ≤
        ∑ q ∈ Finset.Ioc q2 (q2 + ((B - q2) * k) / nblk), f q := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := q2 + ((B - q2) * k) / nblk
      set cur := q2 + ((B - q2) * (k + 1)) / nblk
      have hpc : prev ≤ cur := by
        dsimp only [prev, cur]
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))) _
      have hqp : q2 ≤ prev := Nat.le_add_right _ _
      have hsplit : Finset.Ioc q2 cur = Finset.Ioc q2 prev ∪ Finset.Ioc prev cur := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc q2 prev) (Finset.Ioc prev cur) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine Nat.add_le_add (ih (by omega)) ?_
      calc (cur - prev) * f cur
          = ∑ _ ∈ Finset.Ioc prev cur, f cur := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ioc prev cur, f q :=
            Finset.sum_le_sum fun q hq => hf (Finset.mem_Ioc.mp hq).2
  have h := hfold nblk le_rfl
  rwa [Nat.mul_div_cancel _ hn, Nat.add_sub_of_le hB] at h

def taper8 (b j l h : Nat) :=
  (List.range 8).foldl (fun acc i =>
    let prev := 28799 + ((b-28799)*i)/8
    let cur := 28799 + ((b-28799)*(i+1))/8
    acc+(cur-prev)*spanPrice (cap24000 cur) j l h) 0

def bandPrice (b j l h : Nat) :=
  let d := min b 28799
  (below (exact4dO1_8000 d j) h - below (exact4dO1_8000 d j) l) +
    (if b ≤ 28799 then 0 else taper8 b j l h)

theorem flat_exact {b j h : Nat} (hb : b ≤ 28799) (hj : j ≤ 13920) (hjb : j ≤ b) (hh : h ≤ 4321) :
    below (exact4dO1_8000 b j) h = boxBelow b j h := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [below,boxBelow,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    exact exact4dO1Raw_eq_ambCount24000 _ _ _ (by omega) hj (by omega) hjb
      (fun q hq => by unfold cap24000;rw [ite_eq_left (by omega)];exact hj)

theorem bandPrice_sound {b j l h : Nat} (hb : b ≤ 32160) (hj : j ≤ 13920)
    (hjb : j ≤ b) (hlh : l ≤ h) (hh : h ≤ 4321) :
    bandPrice b j l h ≤ ((core b j).filter (fun n => l ≤ n 3 ∧ n 3 < h)).card := by
  rw [← sub_filter _ _ hlh,← boxBelow_eq,← boxBelow_eq]
  unfold bandPrice
  dsimp only
  have hjd : j ≤ min b 28799 := by omega
  rw [flat_exact (min_le_right _ _) hj hjd hh,flat_exact (min_le_right _ _) hj hjd (by omega)]
  by_cases hsmall : b ≤ 28799
  · simp [hsmall,min_eq_left hsmall]
  rw [if_neg hsmall,min_eq_right (by omega : 28799 ≤ b)]
  rw [sum_boxSpan _ _ _ _ hb hj hlh hh,sum_boxSpan _ _ _ _ (by decide) hj hlh hh]
  have hs : range (b+1) = range (28799+1) ∪ Ioc 28799 b := by
    ext q; simp only [mem_range,mem_Ioc,mem_union];omega
  have hd : Disjoint (range (28799+1)) (Ioc 28799 b) := by
    rw [disjoint_left];intro q h1 h2;have := mem_Ioc.mp h2;have := mem_range.mp h1;omega
  rw [hs,sum_union hd]
  apply Nat.add_le_add_left
  have hc (q : Nat) (hq : q ∈ Ioc 28799 b) : min q (cap24000 q) = cap24000 q := by
    apply min_eq_right
    have := (mem_Ioc.mp hq).1
    unfold cap24000;rw [ite_eq_right (by omega)];omega
  simp only [sum_congr rfl (fun q hq => congrArg (fun d => spanPrice d j l h) (hc q hq))]
  exact riemann_blocks_sum_antitone_lb _ (fun a b hab => span_mono j l h hlh (cap24000_antitone hab))
    28799 b 8 (by decide) (by omega)

/-- Consecutive disjoint half-open degree bands. The lower end can advance
past an unpriced gap. -/
structure Interval where
  lo : Nat
  hi : Nat
deriving Inhabited, DecidableEq

def bandSum (b j : Nat) : List Interval → Nat
  | [] => 0
  | i :: tail => bandPrice b j i.lo i.hi + bandSum b j tail

def ordered : Nat → List Interval → Prop
  | _, [] => True
  | lo,i::tail => lo ≤ i.lo ∧ i.lo ≤ i.hi ∧ i.hi ≤ 4321 ∧ ordered i.hi tail

def inside (xs : List Interval) (t : Nat) := ∃ i ∈ xs, i.lo ≤ t ∧ t < i.hi

private theorem inside_lower {xs : List Interval} {lo t : Nat} (ho : ordered lo xs) (hi : inside xs t) :
    lo ≤ t := by
  induction xs generalizing lo with
  | nil => simpa [inside] using hi
  | cons i xs ih =>
    obtain ⟨i',hi',ht,ht'⟩ := hi
    rcases List.mem_cons.mp hi' with h | h
    · subst i';exact ho.1.trans ht
    · exact ho.1.trans (ho.2.1.trans (ih ho.2.2.2 ⟨_,h,ht,ht'⟩))

noncomputable def selected (b j : Nat) (xs : List Interval) : Finset JetExp := by
  classical exact (core b j).filter (fun n => inside xs (n 3))

theorem mem_selected {b j : Nat} {xs : List Interval} {n : JetExp} :
    n ∈ selected b j xs ↔ n ∈ core b j ∧ inside xs (n 3) := by classical unfold selected; exact mem_filter

theorem bandSum_sound (b j : Nat) (hb : b ≤ 32160) (hj : j ≤ 13920) (hjb : j ≤ b)
    {lo : Nat} {xs : List Interval} (ho : ordered lo xs) : bandSum b j xs ≤ (selected b j xs).card := by
  classical
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    let seg := (core b j).filter (fun n => i.lo ≤ n 3 ∧ n 3 < i.hi)
    have he : selected b j (i::xs) = seg ∪ selected b j xs := by
      ext n; simp only [mem_union,mem_selected,seg,mem_filter,inside,List.mem_cons]
      constructor
      · rintro ⟨hn,a,ha,h1,h2⟩
        rcases ha with rfl|hx
        · exact Or.inl ⟨hn,h1,h2⟩
        · exact Or.inr ⟨hn,_,hx,h1,h2⟩
      · rintro (⟨hn,h1,h2⟩|hR)
        · exact ⟨hn,_,Or.inl rfl,h1,h2⟩
        · obtain ⟨hn,a,ha,h1,h2⟩ := hR
          exact ⟨hn,_,Or.inr ha,h1,h2⟩
    have hd : Disjoint seg (selected b j xs) := by
      rw [disjoint_left];intro n hs ht
      have h0 := (mem_filter.mp hs).2.2
      have h1 := inside_lower ho.2.2.2 ((mem_selected.mp ht).2)
      omega
    rw [he,card_union_of_disjoint hd,bandSum]
    exact Nat.add_le_add (bandPrice_sound hb hj hjb ho.2.1 ho.2.2.1) (ih ho.2.2.2)
end Koala6977.Low.BandCount
namespace Koala6977.Low.FlagReceipt
open Finset MvPolynomial Koala6977.Low.Mark Koala6977.Low.BandCount Koala6977.Low.Frobenius
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Row4Bank24000
open K1_13_2_2 (gradeWeight oldWeight)

def upperB (r b l h : Nat) := min (2*b/r) (2*(b-l)/r + 2*(h-1)/r)
def upperJ (r j l h : Nat) := min (2*j/r) (2*(j-3*l)/r + 3*(2*(h-1)/r))

def checkBands (p : Params) (r b j : Nat) : Nat → List Interval → Bool
  | _, [] => true
  | lo,i::xs =>
    lo ≤ i.lo && i.lo ≤ i.hi && i.hi ≤ 4321 &&
      rejects p (upperB r b i.lo i.hi) (upperJ r j i.lo i.hi) (2*(i.hi-1)/r) &&
      checkBands p r b j i.hi xs

def receipt (p : Params) (r b j : Nat) (xs : List Interval) (fee : Nat) : Bool :=
  0<r && b≤32160 && j≤13920 && j≤b && checkBands p r b j 0 xs &&
  1911342284634230-bandSum b j xs ≤ fee

theorem checked_ordered {p : Params} {r b j lo : Nat} {xs : List Interval}
    (h : checkBands p r b j lo xs = true) : ordered lo xs := by
  induction xs generalizing lo with
  | nil => trivial
  | cons i xs ih =>
    simp only [checkBands,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,ih h.2⟩

theorem checked_reject {p : Params} {r b j lo : Nat} {xs : List Interval}
    (h : checkBands p r b j lo xs = true) {i : Interval} (hi : i ∈ xs) :
    rejects p (upperB r b i.lo i.hi) (upperJ r j i.lo i.hi) (2*(i.hi-1)/r) = true := by
  induction xs generalizing lo with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [checkBands,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hi with rfl|ht
    · exact h.1.2
    · exact ih h.2 ht

theorem receipt_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p)
    {r b j fee : Nat} {xs : List Interval} (hc : receipt p r b j xs fee = true) :
    Module.finrank k ↥(restrictSupport k jetExponents24000 ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ fee := by
  classical
  simp only [receipt,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hr,hb⟩,hj⟩,hjb⟩,hbands⟩,hfee⟩ := hc
  let S := selected b j xs
  let V := restrictSupport k jetExponents24000 ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
  have hSA : S ⊆ jetColumns24000 := fun n hn => (mem_filter.mp (mem_selected.mp hn).1).1
  have hcol : (jetColumns24000 : Set (Fin 4 →₀ Nat)) = jetExponents24000 := jetExponents24000_finite.coe_toFinset
  have hv : V ≤ restrictSupport k (jetColumns24000 : Set (Fin 4 →₀ Nat)) := hcol.symm ▸ (show V ≤ _ from inf_le_left)
  have h := flag_rank ctx.T ctx.P ctx.hP ctx.hht V jetColumns24000 S hv hSA r b j 4320 hr (inside xs) (by
    intro n hn
    obtain ⟨hcore,hi⟩ := mem_selected.mp hn
    obtain ⟨hjet,hb',hj'⟩ := mem_filter.mp hcore
    have ht := (jetExponents24000_finite.mem_toFinset.mp hjet).2.2.1
    refine ⟨⟨?_,?_,ht⟩,hi⟩
    · simpa [Finsupp.weight_apply,Finsupp.sum_fintype,gradeWeight] using hb'
    · simpa [Finsupp.weight_apply,Finsupp.sum_fintype,oldWeight,Nat.mul_comm] using hj')
    (fun _ hf => hf.2) (by
      intro t _ hbad g hg0 hm hgB hgJ hgT
      obtain ⟨i,hi,hl,hu⟩ := hbad
      have ht : t ≤ i.hi-1 := by omega
      have hTu := Nat.div_le_div_right (c:=r) (Nat.mul_le_mul_left 2 ht)
      have hBu := Nat.div_le_div_right (c:=r) (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hl b))
      have hJu := Nat.div_le_div_right (c:=r) (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (Nat.mul_le_mul_left 3 hl) j))
      apply reject_sound ctx p ha (checked_reject hbands hi) g hg0 hm
      · exact hgB.trans (min_le_min le_rfl (Nat.add_le_add hBu hTu))
      · exact hgJ.trans (min_le_min le_rfl (Nat.add_le_add hJu (Nat.mul_le_mul_left 3 hTu)))
      · exact hgT.trans hTu)
  rw [jetColumns24000_card] at h
  have hd := bandSum_sound b j hb hj hjb (checked_ordered hbands)
  change Module.finrank k V ≤ fee
  dsimp only [S] at h
  omega
end Koala6977.Low.FlagReceipt
namespace Koala6977.Low.FlagReceipt
open Koala6977.Low.Mark Koala6977.Low.BandCount
structure Entry where
  p : Params
  r : Nat
  b : Nat
  j : Nat
  bands : List Interval
  fee : Nat
def entryOK (e : Entry) := receipt e.p e.r e.b e.j e.bands e.fee
end Koala6977.Low.FlagReceipt
