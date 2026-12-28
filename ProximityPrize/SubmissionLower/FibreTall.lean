import ProximityPrize.SubmissionLower.FibreTables


import ProximityPrize.SubmissionLower.WideRows
set_option Elab.async false






set_option linter.all false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


variable {e m c : V} {w : Dual} {h j : ℕ} {r z : ι → V} {μ : ι → ℕ} {s : Rate}

def boost (w : Dual) (rt zt : ℕ) : ℕ :=
  if zt = 5 ∧ rt ≤ 8 then min w.x w.y else 0

def mixedTerm (r z : V) : ℕ :=
  r.b * (r.a - if z.a = 0 then 0 else 1)

def forbidden (r z : V) : Bool :=
  decide (r.b = 0) && !(decide (r.a ≤ 5) || (decide (r.a = 6) && decide (6 ≤ z.a)))

def nestPrice (e : V) (w : Dual) (j : ℕ) (r z : V) : ℕ :=
  w.x * gap 7 3 (dot e r) (dot e z) + w.y * gap 9 5 (dot e r) (dot e z) +
  boost w (dot e r) (dot e z) + j*mixedTerm r z

def nestSite (e : V) (w : Dual) (j : ℕ) (miss : Bool) (v : V × V) : Bool :=
  let r := v.1
  let z := v.2
  let k := nestPrice e w j r z + dot w.disc (polarTerm r z) + pairCost w.mix r
  (miss && forbidden r z) || (decide (w.off ≤ k) && decide (w.on ≤ k + dot w.hit r))

def nestCost (e m : V) (w : Dual) (j : ℕ) : Bool :=
  let z := expenses m w
  let k := w.x+w.y
  decide (0 < k) && decide (z.a+j ≤ k*e.a) && decide (z.b+6*j ≤ k*e.b) &&
    decide (z.c ≤ k*e.c) && decide (z.d ≤ k*e.d)

def nestMeet (e m : V) (w : Dual) (j : ℕ) (s : Rate) (h : ℕ) : Prop :=
  w.x * s.nine h + w.y * s.ten h + (fixed m w+6*j) * (131071+h) ≤
  83800*w.off + 178344*w.on + (w.x+w.y) * ((2+dot e m)*(131071+h))

instance (e m : V) (w : Dual) (j : ℕ) (s : Rate) (h : ℕ) : Decidable (nestMeet e m w j s h) := by
  unfold nestMeet
  infer_instance

def nestTicket (ts : List Rate) (e m : V) (w : Dual) (j : ℕ) (miss : Bool) : Bool :=
  nestCost e m w j &&
    (ts.all fun s => decide (nestMeet e m w j s 0) && decide (nestMeet e m w j s 1007)) &&
    (rows m).all (nestSite e w j miss)

def checkNest (ts : List Rate) : List (V × V) → List Dual → Bool
  | [],_ => true
  | _::_,[] => false
  | (e,m)::s,w::ws => nestTicket ts e m w 0 false && checkNest ts s ws

theorem getNest {ts : List Rate} {s : List (V × V)} {ws : List Dual}
    {e m : V} (h : checkNest ts s ws = true) (hm : (e,m) ∈ s) :
    ∃ w, nestTicket ts e m w 0 false = true := by
  induction s generalizing ws with
  | nil => simp at hm
  | cons a s ih =>
    rcases a with ⟨e',m'⟩
    cases ws with
    | nil => simp [checkNest] at h
    | cons w ws =>
      rw [checkNest,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he|he
      · cases he
        exact ⟨w,h.1⟩
      · exact ih h.2 he

theorem nestInterp (hh : h ≤ 1007)
    (h0 : nestMeet e m w j s 0) (h1 : nestMeet e m w j s 1007) :
    nestMeet e m w j s h := by
  unfold nestMeet Rate.nine Rate.ten at *
  have ha := Nat.mul_le_mul_left (1007-h) h0
  have hb := Nat.mul_le_mul_left h h1
  zify [hh] at ha hb ⊢
  linarith only [ha,hb]

theorem nestEnough (hw : nestCost e m w j = true) :
    0 < w.x+w.y ∧ dot (expenses m w) c + j*(c.a+6*c.b) ≤ (w.x+w.y)*dot e c := by
  simp only [nestCost,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h,h1⟩,h2⟩,h3⟩,h4⟩ := hw
  refine ⟨h,?_⟩
  unfold dot
  linarith only [Nat.mul_le_mul_right c.a h1,Nat.mul_le_mul_right c.b h2,
    Nat.mul_le_mul_right c.c h3,Nat.mul_le_mul_right c.d h4]

def quarticShape (v : V × V) : Bool :=
  decide (v.1.a=1) && decide (v.1.b=4) && decide (v.1.c=0) && decide (v.1.d=0) &&
  decide (v.2.a=7) && decide (v.2.b=1) && decide (v.2.c=0) && decide (v.2.d=0)

def nestShapes := (shapes 11).filter fun v => !quarticShape v

theorem Totals.sumRaw (ht : Totals d t m c r z) (aux : ι → ℕ)
    (term : ∀ i, (1-t i)*w.off + t i*w.on ≤
      aux i + dot w.disc (polarTerm (r i) (z i)) + pairCost w.mix (r i) +
      dot w.hit ((r i).map (t i * ·))) :
    83800*w.off + 178344*w.on ≤ (∑ i, aux i) + fixed m w*d + dot (expenses m w) c := by
  have net := sum_le_sum (s := univ) (fun i _ => term i)
  simp only [sum_add_distrib,← sum_mul,ht.on,ht.off] at net
  apply net.trans
  simp only [dot, polarTerm, pairCost, V.map, sum_add_distrib, ← mul_sum]
  have cert := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (le_refl (∑ i, aux i))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.disc.a ht.sa.2.2) (Nat.mul_le_mul_left w.disc.b ht.sb.2.2)) (Nat.mul_le_mul_left w.disc.c ht.sc.2.2)) (Nat.mul_le_mul_left w.disc.d ht.sd.2.2)))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.mix.ab ht.ab) (Nat.mul_le_mul_left w.mix.ac ht.ac)) (Nat.mul_le_mul_left w.mix.ad ht.ad)) (Nat.mul_le_mul_left w.mix.bc ht.bc)) (Nat.mul_le_mul_left w.mix.bd ht.bd)) (Nat.mul_le_mul_left w.mix.cd ht.cd)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.hit.a ht.sa.2.1) (Nat.mul_le_mul_left w.hit.b ht.sb.2.1)) (Nat.mul_le_mul_left w.hit.c ht.sc.2.1)) (Nat.mul_le_mul_left w.hit.d ht.sd.2.1))
  refine le_trans cert ?_
  unfold fixed expenses pairCost polarTerm dot
  ring_nf
  exact le_rfl


theorem boosted {x y rt zt cnt l : ℕ}
    (h9 : gap 7 3 rt zt ≤ cnt+(9-l))
    (h10 : gap 8 4 rt zt ≤ cnt+(10-l))
    (h11 : gap 9 5 rt zt ≤ cnt+(11-l)) :
    x*gap 7 3 rt zt + y*gap 9 5 rt zt + (if zt=5 ∧ rt≤8 then min x y else 0) ≤
      x*(cnt+(9-l)) + y*(cnt+(11-l)) := by
  split
  next h =>
    have hh : gap 7 3 rt zt+1 ≤ cnt+(9-l) ∨ gap 9 5 rt zt+1 ≤ cnt+(11-l) := by
      unfold gap at *
      split_ifs at * <;> omega
    rcases hh with hh|hh
    · have h1 := Nat.mul_le_mul_left x hh
      rw [Nat.mul_succ] at h1
      have h2 := Nat.mul_le_mul_left y h11
      omega
    · have h1 := Nat.mul_le_mul_left y hh
      rw [Nat.mul_succ] at h1
      have h2 := Nat.mul_le_mul_left x h9
      omega
  next =>
    rw [add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_left x h9) (Nat.mul_le_mul_left y h11)

variable {ts : List Rate} {miss : Bool}

theorem Model.nestClaim (M : Model (131071+h) n L pin msg t A) (hh : h ≤ 1007)
    (ha : A ≠ 0) (h9 : Peaks 7 3 pin msg μ A) (h10 : Peaks 8 4 pin msg μ A)
    (h11 : Peaks 9 5 pin msg μ A) (hs : s ∈ ts)
    (hw : nestTicket ts M.e M.m w j miss = true)
    (hm : ∀ i, miss = true → forbidden (M.r i) (M.z i) = false)
    (hj : j*(∑ i, mixedTerm (M.r i) (M.z i)) ≤ j*(6*(131071+h)+M.c.a+6*M.c.b)) :
    s.nine h ≤ (∑ i, (9-μ i)) + L ∨ s.ten h ≤ (∑ i, (11-μ i)) + L := by
  simp only [nestTicket,Bool.and_eq_true] at hw
  have hc := List.all_eq_true.mp hw.1.2 s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have h0 := nestInterp hh hc.1 hc.2
  unfold nestMeet at h0
  obtain ⟨hpos,hcst⟩ := nestEnough (c := M.c) hw.1.1
  let aux := fun i => w.x*(M.v i+(9-μ i)) + w.y*(M.v i+(11-μ i)) +
    j*mixedTerm (M.r i) (M.z i)
  have hx (i : ι) : nestPrice M.e w j (M.r i) (M.z i) ≤ aux i := by
    exact Nat.add_le_add_right (boosted (M.localGap ha h9 i) (M.localGap ha h10 i)
      (M.localGap ha h11 i)) _
  have term (i : ι) : (1-t i)*w.off + t i*w.on ≤
      aux i + dot w.disc (polarTerm (M.r i) (M.z i)) + pairCost w.mix (M.r i) +
      dot w.hit ((M.r i).map (t i * ·)) := by
    have hv : fits M.m (M.r i) (M.z i) :=
      ⟨M.totals.sa.1 i,M.totals.sb.1 i,M.totals.sc.1 i,M.totals.sd.1 i⟩
    have hl := List.all_eq_true.mp hw.2 _ (in_rows hv)
    have hno : (miss && forbidden (M.r i) (M.z i)) = false := by
      cases he : miss
      · rfl
      · simp [hm i he]
    simp only [nestSite,hno,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hh' := hx i
    rcases M.totals.bits i with h|h
    · simp only [h, Nat.sub_zero,one_mul,zero_mul,add_zero,V.map,dot,mul_zero]
      exact hl.1.trans (Nat.add_le_add_right (Nat.add_le_add_right hh' _) _)
    · simp only [h, Nat.sub_self,one_mul,zero_mul,zero_add,V.map]
      exact hl.2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hh' _) _) _)
  have hnet := M.totals.sumRaw aux term
  simp only [aux,sum_add_distrib,← mul_sum] at hnet
  have hL := Nat.mul_le_mul_left (w.x+w.y) M.height
  have hfinal : w.x*s.nine h+w.y*s.ten h ≤
      w.x*((∑ i, (9-μ i))+L) + w.y*((∑ i, (11-μ i))+L) := by
    linarith only [h0,hnet,hL,hcst,hj]
  by_contra! hnot
  have h3 := Nat.mul_le_mul_left w.x hnot.1
  have h4 := Nat.mul_le_mul_left w.y hnot.2
  simp only [Nat.mul_succ] at h3 h4
  omega

end Aster71.Fibre.Ledger
end
end

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
namespace Aster71.Fibre.Ledger

-- Low nibble gives the width of each subsequent coefficient in bits.
private def unpackFibreNestedTable (n : ℕ) : Dual :=
  let b := n % 16
  let u := fun i : ℕ => (n >>> (4+i*b)) % (1 <<< b)
  ⟨u 0,u 1,u 2,u 3,⟨u 4,u 5,u 6,u 7⟩,⟨u 8,u 9,u 10,u 11⟩,⟨u 12,u 13,u 14,u 15,u 16,u 17⟩⟩

def nestedRates : List Rate := [
  ⟨1723937, 9, 2014923, 11⟩,
  ⟨1737937, 9, 2010923, 11⟩,
  ⟨1750937, 9, 2006423, 11⟩,
  ⟨1760937, 9, 2001923, 11⟩,
  ⟨1775937, 9, 1994923, 11⟩,
  ⟨1790937, 9, 1988923, 11⟩]

def nestedTable : List Dual := [
  0x99104,0x198104,0x10000001087104,0x2c0012000000000000080000c0b81a098,0x11240000000b483,0x5301000000000088204,0x201001000000aa204,0x208000040d483,
  0x14000000d0000000009242816,0x2010000c0f083,0x408000080d083,0x4080000c0cc83,0x1008013,0x40000300000000081004037,0x180610004000c00d5c815,0x280420102000000f78c25,
  0x302000100200ec214,0x402000000200ca214,0x400080000000000070000b9008077,0x3000080000000bae2016,0x100a00004001800e58a15,0x102000100500d8214,0x20000800000009241c16,0xc00000e0000000000f4f430158,
  0x10000002086104,0x408000000b483,0x401000080d083,0x608000040b083,0x400000000000000130000d8808077,0x20006000000b58805,0x3008000060004009c8815,0x8c0000007a80000000000000e21c40a9075b,
  0x100000050e9114,0xa02000000000cc214,0x40000000040084114,0x100200010a8204,0x4084104,0x500000aa214,0x10000004084104,0x10000005083104,
  0x10000006082104,0x30c013,0x30c013,0x197104,0x1000000fc83,0x300200000100400ad0615,0x3518241a0302000000010000000090901f038,0x280102007001000000e383016,
  0x10000c0f083,0x280103000000012000c5f1c26,0x408000040b083,0x1008013,0x4100000840415,0x200400004100800c58815,0x200400004101800c48815,0x1c0080000004800088000c0f88077,
  0x10000c1000003ba81c26,0xc0070000004010020000a5288077,0x700003000000000dfbca877,0x1000008f883,0x201000080d083,0x702000000100cb214,0x600080000000000070000b9008077,0x30008000000f78a15,
  0x2000182000000aaa2436,0x900006900f58c1a098,0x850017000000000000050505ab9c200e8,0x10008000040830425,0x30000000500004200803e0e048,0x1000018f083,0x1000020ec83,0x1a000000000000af00e3341a098,
  0x28a013,0x10000009241406,0x800000010000000a5486017,0x2a00020000000005001200008a7815068,0x180082007001000000a282036,0x180810000000000bdca05,0x38010000000100c000a9e1836,0x400080000000000070000b9008077,
  0x260900000420084b1c460a9,0x1000c000010100400089e1826,0x10018000018100b000b622036,0x4100000b58815,0x4100000b58835,0x1000000d883,0x300610000000000948805,0x602000000000aa214,
  0x100100000aa204,0x10004008921016,0x100300000aa214,0x800000003000044008e4a10078,0x1000010d083,0x1000018cc83,0x208013,0x1000000bae1816,
  0x60000001000000099306017,0x340002a00000000007000000000964b068129,0x180a10000000000decc05,0x2e008000000000001c0009d1c8077,0x2e09000007200b0bbc620e9,0x2200140000001c07000a0000ece230158,0x142000000d752c36,0x120000000100000000888818018,
  0x840012020000000700000000eaea30158,0xa00006810000000edd8d017,0x5000000007000015000ab2b8540c9,0x20000001098114,0x1000008b083,0x208013,0x1000000e382016,0x100000000300000000e8e828038,
  0x34000800000000030000000084841a098,0x4401c0000001000000e793436,0xc1000240bdd1c26,0x142000000db63066,0xc00000010000000d1a0a017,0x900004010000000c990c037,0x800000010000e00b0f06057,0x20000000088114,
  0x1000000000000e00b9008077,0x1000000081005017,0xb0000000200000000a5a51f028,0x548000230000000000002300000000000bd97b0a9075b,0x181000100b242036,0xb00000010000000c5889837,0x430000000007000002b800a69ec1c020a,0x260000000100000000a8a818198,
  0x100000008d186017,0x1a000000005000000000c9648980f9,0x400001603000000009c9c200f8,0x130000000200000200b4b2230a8,0x1000000095287017,0x18000000005000000000c7638a80f9,0x800000010000000a5489057,0x1000000095287037,
  0x1c700000000000690000000000000f8e7c70d00240d,0x23000000000000a22a221ee0abc,0x5000000000bd5e89c1b9,0x297104,0x340000000000002300e3c01a098,0x409000000b483,0x500c00000000000840615,0x4000800000000000b0000b8c08077,
  0x60008000000f78a15,0x1000006800000000c588a077,0x1000010f483,0x6080000009083,0x10020001086114,0x1000018f083,0x2000018f083,0x2000020ec83,
  0x34000000000000af00e3341a098,0x28a013,0x2000000c8ebc3827,0x5000004000280ce91c26,0x3006100000004218b8805,0x60001420000009a62016,0x100010040c8204,0x300001000c0828415,
  0x2000008b083,0x1000000000002600d8808077,0x100000b58805,0x600000040000a808ec85827,0xf0000000b00005800bc641a098,0x500001000c0a38435,0xa00000000a6a61a098,0x20000020003008961436,
  0x460000000000097d2f875051b,0x396104,0x2000008d483,0x10080009083,0x2000010d083,0x3000010d083,0x570000000000006900c0571a098,0x340000000000008c00c0341a098,
  0x1000d883,0x18000000f0000f00d9388077,0x4000005000600a921c26,0x300000b58815,0x495104,0x70000001098114,0x4e00000000000f00d9388077,0x3700000000001a80d8dc8077,
  0x1001d083,0x8820215,0x60000002086114,0xa00000a50255,0x594104,0x693104,0x792104,0x891104,
  0x7e013,0x7e013].map unpackFibreNestedTable


theorem checkedNested : checkNest nestedRates nestShapes nestedTable = true := by decide +kernel

def highMixed : Dual := ⟨71,66,434,434,⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨26,0,0,0,0,0⟩⟩
def highDiv : Dual := ⟨1,1,5,6,⟨0,1,0,0⟩,⟨0,0,0,0⟩,⟨1,0,0,0,0,0⟩⟩

theorem checkedMixed : nestTicket nestedRates ⟨1,4,0,0⟩ ⟨7,1,0,0⟩ highMixed 46 false = true := by
  decide +kernel
theorem checkedDiv : nestTicket nestedRates ⟨1,4,0,0⟩ ⟨7,1,0,0⟩ highDiv 0 true = true := by
  decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Fibre.Ledger

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]




variable {k : Type} [Field k] {A F G : B k} {L n d : ℕ} {pin msg : ι → k} {t : ι → ℕ}


theorem Model.thirteen [CharP k 2130706433] {h : ℕ} {μ : ι → ℕ} {s : Rate}
    (M : Model (131071+h) 11 L pin msg t A) (hi : Function.Injective pin) (hh : h ≤ 1007)
    (ha : A ≠ 0) (h9 : Peaks 7 3 pin msg μ A) (h10 : Peaks 8 4 pin msg μ A)
    (h11 : Peaks 9 5 pin msg μ A) (hs : s ∈ nestedRates) :
    s.nine h ≤ (∑ i, (9-μ i)) + L ∨ s.ten h ≤ (∑ i, (11-μ i)) + L := by
  by_cases hq : quarticShape (M.e,M.m) = true
  · simp only [quarticShape,Bool.and_eq_true,decide_eq_true_eq] at hq
    obtain ⟨⟨⟨⟨⟨⟨⟨ea,eb⟩,ec⟩,ed⟩,ma⟩,mb⟩,mc⟩,md⟩ := hq
    have he : M.e = ⟨1,4,0,0⟩ := by
      change V.mk M.e.a M.e.b M.e.c M.e.d = _
      rw [ea,eb,ec,ed]
    have hm : M.m = ⟨7,1,0,0⟩ := by
      change V.mk M.m.a M.m.b M.m.c M.m.d = _
      rw [ma,mb,mc,md]
    rcases M.special hi ma mb with h|h
    · refine M.nestClaim (j := 46) (miss := false) (w := highMixed)
        hh ha h9 h10 h11 hs ?_ (by simp) (Nat.mul_le_mul_left _ h)
      rw [he,hm]
      exact checkedMixed
    · refine M.nestClaim (j := 0) (miss := true) (w := highDiv)
        hh ha h9 h10 h11 hs ?_ ?_ (by simp)
      · rw [he,hm]
        exact checkedDiv
      · intro i _
        by_cases hz : (M.r i).b = 0
        · rcases h i hz with hv|⟨hv,ht⟩
          · simp [forbidden,hv]
          · simp [forbidden,hv,ht]
        · simp [forbidden,hz]
  · have hk : (M.e,M.m) ∈ nestShapes :=
      List.mem_filter.mpr ⟨M.key,by simp [hq]⟩
    obtain ⟨w,hw⟩ := getNest checkedNested hk
    exact M.nestClaim hh ha h9 h10 h11 hs hw (by simp) (by simp)

end Aster71.Fibre.Ledger
end
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
local notation "DrC100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem tFlip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem tFlip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem tFlip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem tFlip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem tFlip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem tFlip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem tDie1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem tDie111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem tDie11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem tDie1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem tDie2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem tDie11113 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem tDie1123 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem tDie223 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
private theorem tDie133 (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem tDie233 (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem tDie333 (hi : Raw.index H≤6) : (pd 3 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
theorem expand0000000000001 (hi : Raw.index H≤6) :
    (DrC100 (T H)) =
    1 * z^14 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))))) +
    12 * z^13 * T (DrC100 H) +
    66 * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))))) +
    220 * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    495 * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    792 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    924 * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    -2 * z^12 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))))) +
    -24 * z^11 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))))) +
    -132 * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    -440 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    -990 * z^8 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) := by
  rw [expand000000000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,tFlip10,tFlip20,tFlip21,tFlip30,tFlip31,tFlip32,tDie1111111 hi,tDie111112 hi]
  all_goals ring1
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
local notation "dvdRight" => dvd_mul_of_dvd_right
local notation "dvdLeft" => dvd_mul_of_dvd_left
local notation "dvdAdd" => dvd_add
local notation "divPart" => partial_local
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Pr7000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))
local notation "Pr8000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))
local notation "Pr9000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))))
local notation "PrA000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))))
local notation "PrB100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))))))
local notation "PrA100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))))
local notation "PrA200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))))
local notation "PrA001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))))
local notation "Pr9100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))))
local notation "Pr9200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))))
local notation "Pr9001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))))
local notation "Pr8101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr6201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr6020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))))))
local notation "Pr6011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q)))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr5201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr5020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))))
local notation "Pr5011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q))))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr4400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr4500" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))))
local notation "Pr4011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q)))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3500" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "Pr3011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q))))
local notation "Pr3002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 q))))
local notation "P0011" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "P0012" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 q)))
local notation "Pr2111" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 3 q))))
local notation "P0022" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))
local notation "Pr2030" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 (divPart 2 q))))
local notation "P0111" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr1301" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "P0112" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "Pr1220" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "P0122" q:max => divPart 0 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "P0222" q:max => divPart 0 (divPart 2 (divPart 2 (divPart 2 q)))
local notation "P1111" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr0410" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "P1112" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "P1122" q:max => divPart 1 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "DrB000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))))
local notation "DrC000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))))
local notation "DrC100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))))
local notation "DrB100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))))
local notation "DrB010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "DrA200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))))
local notation "DrA110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))))
local notation "DrA020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))))
local notation "DrA030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))))
local notation "DrA001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr9210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr9220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))))
local notation "Dr9110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))))
local notation "Dr9120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))))
local notation "Dr9030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr8410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))))
local notation "Dr8310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr8210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr7500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr7600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))))
local notation "Dr7410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q)))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr6002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr5101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))
local notation "Dr5002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr4002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3500" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr2500" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "D0111" q:max => pd 0 (pd 1 (pd 1 (pd 1 q)))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "D0112" q:max => pd 0 (pd 1 (pd 1 (pd 2 q)))
local notation "D0122" q:max => pd 0 (pd 1 (pd 2 (pd 2 q)))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem tallLowDrop2x0 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=72) (by decide) (by decide))
  have eq : (72:Form k) * (z^8 * T (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) =
    (336*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (11*z^0) * (DrA001 (T H)) +
    (-21*z^2) * (DrA100 (T H)) +
    (24*z^1) * (Dr9200 (T H)) +
    (-9*z^0) * (Dr8300 (T H)) + z^10 * (-5*z^4*T (DrB000 H) +
    -44*z^3*T (DrA100 H) +
    -162*z^2*T (Dr9200 H) +
    -312*z^1*T (Dr8300 H) +
    -294*z^0*T (Dr7400 H) +
    12*z^1*T (Dr9110 H) +
    54*z^0*T (Dr8210 H) +
    12*z^0*T (Dr9020 H)) := by
    rw [expand00000000003 α β hi,expand00000000001 α β hi,expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (PrA001 h₀) _)) (dvdRight (PrA100 h₀) _)) (dvdRight (Pr9200 h₀) _)) (dvdRight (Pr8300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop3x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=48) (by decide) (by decide))
  have eq : (48:Form k) * (z^7 * T (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) =
    (10*z^0) * (Dr9001 (T H)) +
    (10*z^3) * (DrA000 (T H)) +
    (-54*z^2) * (Dr9100 (T H)) +
    (63*z^1) * (Dr8200 (T H)) +
    (-24*z^0) * (Dr7300 (T H)) + z^9 * (-5*z^4*T (DrA000 H) +
    -40*z^3*T (Dr9100 H) +
    -126*z^2*T (Dr8200 H) +
    -192*z^1*T (Dr7300 H) +
    -126*z^0*T (Dr6400 H) +
    36*z^1*T (Dr8110 H) +
    144*z^0*T (Dr7210 H) +
    36*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr9001 h₀) _) (dvdRight (PrA000 h₀) _)) (dvdRight (Pr9100 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallLowDrop3x2 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (21 * (Dr7410 H) + 21 * (Dr8220 H) + 4 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=660) (by decide) (by decide))
  have eq : (660:Form k) * (z^8 * T (21 * (Dr7410 H) + 21 * (Dr8220 H) + 4 * (Dr9030 H))) =
    (-7392*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (2640*z^8) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (21*z^1) * (DrB100 (T H)) +
    (-11*z^0) * (DrA200 (T H)) + z^9 * (-10*z^5*T (DrC000 H) +
    -121*z^4*T (DrB100 H) +
    -660*z^3*T (DrA200 H) +
    -2145*z^2*T (Dr9300 H) +
    -4620*z^1*T (Dr8400 H) +
    -6930*z^0*T (Dr7500 H) +
    -2*z^3*T (DrB010 H) +
    22*z^2*T (DrA110 H) +
    330*z^1*T (Dr9210 H) +
    1650*z^0*T (Dr8310 H) +
    44*z^1*T (DrA020 H) +
    440*z^0*T (Dr9120 H)) := by
    rw [expand000000000001 α β hi,expand000000000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (PrB100 h₀) _)) (dvdRight (PrA200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallLowDrop3x3 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr9220 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (21 * (Dr8410 H) + 21 * (Dr9220 H) + 4 * (DrA030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=990) (by decide) (by decide))
  have eq : (990:Form k) * (z^8 * T (21 * (Dr8410 H) + 21 * (Dr9220 H) + 4 * (DrA030 H))) =
    (-6468*z^8) * T (iter 0 2 ((Dr5600 H))) +
    (-2970*z^8) * T (iter 0 0 ((Dr9220 H))) +
    (3960*z^8) * T (iter 0 2 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (7*z^0) * (DrC100 (T H)) + z^9 * (-7*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))))))) +
    -84*z^4*T (DrC100 H) +
    -462*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))))))) +
    -1540*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    -3465*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    -5544*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) +
    14*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))))))) +
    168*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))))))) +
    924*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))))))) +
    3080*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) := by
    rw [expand0000000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀))))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallLowDrop4x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^7 * T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) =
    (54*z^1) * (Dr8001 (T H)) +
    (85*z^4) * (Dr9000 (T H)) +
    (-72*z^0) * (Dr7101 (T H)) +
    (-450*z^3) * (Dr8100 (T H)) +
    (756*z^2) * (Dr7200 (T H)) +
    (-504*z^1) * (Dr6300 (T H)) +
    (126*z^0) * (Dr5400 (T H)) + z^10 * (5*z^3*T (Dr9000 H) +
    9*z^2*T (Dr8100 H) +
    -36*z^1*T (Dr7200 H) +
    -84*z^0*T (Dr6300 H) +
    -36*z^1*T (Dr8010 H) +
    -144*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr8001 h₀) _) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop4x3 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=220) (by decide) (by decide))
  have eq : (220:Form k) * (z^9 * T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H))) =
    (-3718*z^9) * T (iter 0 1 ((Dr5600 H))) +
    (5280*z^9) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (-1320*z^9) * T (iter 0 2 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (9*z^2) * (DrB100 (T H)) + z^10 * (-9*z^5*T (DrC000 H) +
    -99*z^4*T (DrB100 H) +
    -495*z^3*T (DrA200 H) +
    -1485*z^2*T (Dr9300 H) +
    -2970*z^1*T (Dr8400 H) +
    -4158*z^0*T (Dr7500 H) +
    18*z^3*T (DrB010 H) +
    198*z^2*T (DrA110 H) +
    990*z^1*T (Dr9210 H) +
    2970*z^0*T (Dr8310 H)) := by
    rw [expand000000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (PrB100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop4x4 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr9220 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (2 * (Dr7600 H) + 15 * (Dr8410 H) + 18 * (Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^9 * T (2 * (Dr7600 H) + 15 * (Dr8410 H) + 18 * (Dr9220 H))) =
    (14*z^9) * T (iter 0 2 ((Dr5600 H))) +
    (81*z^9) * T (iter 0 0 ((Dr9220 H))) +
    (60*z^9) * T (iter 0 2 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (-15*z^9) * T (iter 0 3 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop5x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) =
    (63*z^2) * (Dr6001 (T H)) +
    (20*z^5) * (Dr7000 (T H)) +
    (-168*z^1) * (Dr5101 (T H)) +
    (-175*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (Dr4201 (T H)) +
    (-21*z^0) * (Dr2500 (T H)) +
    (420*z^3) * (Dr5200 (T H)) +
    (140*z^1) * (Dr3400 (T H)) +
    (-385*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * (1*z^2*T (Dr7000 H) +
    14*z^1*T (Dr6100 H) +
    21*z^0*T (Dr5200 H) +
    14*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop5x3 (hi : Raw.index H≤6) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^8 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (840*z^8) * T (iter 0 0 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-420*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (-6*z^1) * (Dr9001 (T H)) +
    (-22*z^4) * (DrA000 (T H)) +
    (-225*z^0) * (Dr8101 (T H)) +
    (150*z^3) * (Dr9100 (T H)) + z^10 * (103*z^4*T (DrA000 H) +
    724*z^3*T (Dr9100 H) +
    2106*z^2*T (Dr8200 H) +
    3144*z^1*T (Dr7300 H) +
    2226*z^0*T (Dr6400 H) +
    -150*z^2*T (Dr9010 H) +
    -900*z^1*T (Dr8110 H) +
    -1800*z^0*T (Dr7210 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (PrA000 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr9100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop5x4 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=9) (by decide) (by decide))
  have eq : (9:Form k) * (z^8 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (19*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (-150*z^8) * T (iter 0 0 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (60*z^8) * T (iter 0 1 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-5*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop5x5 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=9) (by decide) (by decide))
  have eq : (9:Form k) * (z^8 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H))) =
    (19*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (-150*z^8) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (60*z^8) * T (iter 0 2 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-5*z^8) * T (iter 0 3 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop5x6 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr9220 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr7600 H) + 15 * (Dr8410 H) + 30 * (Dr9220 H) + 10 * (DrA030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^8 * T ((Dr7600 H) + 15 * (Dr8410 H) + 30 * (Dr9220 H) + 10 * (DrA030 H))) =
    (7*z^8) * T (iter 0 2 ((Dr5600 H))) +
    (-45*z^8) * T (iter 0 0 ((Dr9220 H))) +
    (-150*z^8) * T (iter 0 2 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (55*z^8) * T (iter 0 3 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop6x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=4)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^4 * T ((D1122 H))) =
    (1*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-2*z^3) * (D0111 (T H)) +
    (1*z^0) * (D1122 (T H)) +
    (1*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (1*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (D0122 (T H)) +
    (4*z^2) * (D0112 (T H)) +
    (-2*z^3) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^11 * (0) := by
    rw [expand1111 α β hi,expand1112 α β hi,expand0111 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P1111 h₀) _) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P1122 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdRight (P0012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop6x5 (hi : Raw.index H≤6) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^8 * T ((Dr5220 H))) =
    (-1008*z^8) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (112*z^8) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (66*z^2) * (Dr8001 (T H)) +
    (404*z^5) * (Dr9000 (T H)) +
    (240*z^1) * (Dr7101 (T H)) +
    (-1845*z^4) * (Dr8100 (T H)) +
    (-420*z^0) * (Dr6201 (T H)) +
    (2520*z^3) * (Dr7200 (T H)) +
    (-1120*z^2) * (Dr6300 (T H)) +
    (126*z^0) * (Dr4500 (T H)) + z^11 * (29*z^3*T (Dr9000 H) +
    12*z^2*T (Dr8100 H) +
    -348*z^1*T (Dr7200 H) +
    -616*z^0*T (Dr6300 H) +
    -270*z^1*T (Dr8010 H) +
    -960*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000113 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000011111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr6201 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr4500 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop6x6 (hi : Raw.index H≤6) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=1638) (by decide) (by decide))
  have eq : (1638:Form k) * (z^8 * T ((Dr6220 H))) =
    (-70*z^8) * T (iter 0 0 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (406*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (28*z^8) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-70*z^1) * (Dr9001 (T H)) +
    (-155*z^4) * (DrA000 (T H)) +
    (90*z^0) * (Dr8101 (T H)) +
    (770*z^3) * (Dr9100 (T H)) +
    (-1260*z^2) * (Dr8200 (T H)) +
    (840*z^1) * (Dr7300 (T H)) +
    (-210*z^0) * (Dr6400 (T H)) + z^11 * (-5*z^3*T (DrA000 H) +
    -10*z^2*T (Dr9100 H) +
    45*z^1*T (Dr8200 H) +
    120*z^0*T (Dr7300 H) +
    40*z^1*T (Dr9010 H) +
    180*z^0*T (Dr8110 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (PrA000 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr9100 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdRight (Pr6400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop6x7 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=81) (by decide) (by decide))
  have eq : (81:Form k) * (z^8 * T ((Dr7220 H))) =
    (-14*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (-60*z^8) * T (iter 0 0 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (15*z^8) * T (iter 0 1 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (7*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop6x8 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=81) (by decide) (by decide))
  have eq : (81:Form k) * (z^8 * T ((Dr8220 H))) =
    (-14*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (-60*z^8) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (15*z^8) * T (iter 0 2 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (7*z^8) * T (iter 0 3 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop6x9 (hi : Raw.index H≤6) (hz1 : ((Dr9220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-4) ∣ T ((D0222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^4 * T ((D0222 H))) =
    (1*z^0) * (D0222 (T H)) +
    (-1*z^3) * (D0111 (T H)) +
    (-3*z^1) * (D0122 (T H)) +
    (3*z^2) * (D0112 (T H)) + z^11 * (0) := by
    rw [expand0222 α β hi,expand0111 α β hi,expand0122 α β hi,expand0112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P0222 h₀) _) (dvdRight (P0111 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x5 (hi : Raw.index H≤6) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^8 * T ((Dr6030 H))) =
    (-84*z^8) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (56*z^8) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-168*z^8) * T (iter 0 5 ((D1122 H))) +
    (-39*z^2) * (Dr8001 (T H)) +
    (20*z^5) * (Dr9000 (T H)) +
    (120*z^1) * (Dr7101 (T H)) +
    (-45*z^4) * (Dr8100 (T H)) +
    (-84*z^0) * (Dr6201 (T H)) +
    (28*z^2) * (Dr6300 (T H)) + z^11 * (-12*z^2*T (Dr8100 H) +
    -48*z^1*T (Dr7200 H) +
    -56*z^0*T (Dr6300 H) +
    -18*z^1*T (Dr8010 H) +
    -48*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000113 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr6201 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x6 (hi : Raw.index H≤6) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=120) (by decide) (by decide))
  have eq : (120:Form k) * (z^8 * T ((Dr7030 H))) =
    (-5*z^8) * T (iter 0 0 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-7*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (14*z^8) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-189*z^8) * T (iter 0 6 ((D1122 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x7 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^8 * T ((Dr8030 H))) =
    (14*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (-21*z^8) * T (iter 0 0 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (12*z^8) * T (iter 0 1 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-7*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x8 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^8 * T ((Dr9030 H))) =
    (14*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (-21*z^8) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (12*z^8) * T (iter 0 2 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-7*z^8) * T (iter 0 3 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop7x9 (hi : Raw.index H≤6) (hz1 : ((Dr9220 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((DrA030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((DrA030 H))) =
    (-3*z^8) * T (iter 0 0 ((Dr9220 H))) +
    (-3*z^8) * T (iter 0 2 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (1*z^8) * T (iter 0 3 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x0 (hi : Raw.index H≤6) (hz6 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-5) ∣ T ((Dr0410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=5)
  apply strip_unit (small_unit (n:=20) (by decide) (by decide))
  have eq : (20:Form k) * (z^5 * T ((Dr0410 H))) =
    (240*z^5) * T (iter 0 1 ((D1122 H))) +
    (10*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    (-5*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-14*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (20*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (-60*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    (60*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (-90*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (15*z^0) * (Dr0410 (T H)) +
    (10*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (15*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-10*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    (10*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) +
    (60*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    (20*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-10*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) + z^11 * (-1*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00111 α β hi,expand00011 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr3002 h₀) _)) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1220 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x3 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0) (hz7 : ((D0222 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=560) (by decide) (by decide))
  have eq : (560:Form k) * (z^7 * T ((Dr3410 H))) =
    (112*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-1680*z^7) * T (iter 0 4 ((D1122 H))) +
    (-672*z^7) * T (iter 0 4 ((D0222 H))) +
    (-112*z^2) * (Dr7001 (T H)) +
    (-61*z^5) * (Dr8000 (T H)) +
    (280*z^1) * (Dr6101 (T H)) +
    (440*z^4) * (Dr7100 (T H)) +
    (-168*z^0) * (Dr5201 (T H)) +
    (-980*z^3) * (Dr6200 (T H)) +
    (56*z^0) * (Dr3500 (T H)) +
    (896*z^2) * (Dr5300 (T H)) +
    (-350*z^1) * (Dr4400 (T H)) + z^11 * (-1*z^2*T (Dr8000 H) +
    -16*z^1*T (Dr7100 H) +
    -28*z^0*T (Dr6200 H) +
    -16*z^0*T (Dr7010 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x4 (hi : Raw.index H≤6) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0) (hz7 : ((D0222 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^7 * T ((Dr4410 H))) =
    (-1*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (2*z^7) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-42*z^7) * T (iter 0 5 ((D1122 H))) +
    (-20*z^7) * T (iter 0 5 ((D0222 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x5 (hi : Raw.index H≤6) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=90) (by decide) (by decide))
  have eq : (90:Form k) * (z^7 * T ((Dr5410 H))) =
    (5*z^7) * T (iter 0 0 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (1*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (-2*z^7) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-63*z^7) * T (iter 0 6 ((D1122 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x6 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^7 * T ((Dr6410 H))) =
    (2*z^7) * T (iter 0 0 ((Dr5600 H))) +
    (24*z^7) * T (iter 0 0 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (-6*z^7) * T (iter 0 1 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-1*z^7) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x7 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0) (hz4 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr7410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=27) (by decide) (by decide))
  have eq : (27:Form k) * (z^7 * T ((Dr7410 H))) =
    (2*z^7) * T (iter 0 1 ((Dr5600 H))) +
    (24*z^7) * T (iter 0 1 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (-6*z^7) * T (iter 0 2 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) +
    (-1*z^7) * T (iter 0 3 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop8x8 (hi : Raw.index H≤6) (hz1 : ((Dr9220 H))=0) (hz2 : (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))=0) (hz3 : (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr8410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=7) (by decide) (by decide))
  have eq : (7:Form k) * (z^7 * T ((Dr8410 H))) =
    (-3*z^7) * T (iter 0 0 ((Dr9220 H))) +
    (4*z^7) * T (iter 0 2 (7 * (Dr6410 H) + 6 * (Dr7220 H) + (Dr8030 H))) +
    (-1*z^7) * T (iter 0 3 (21 * (Dr5410 H) + 21 * (Dr6220 H) + 4 * (Dr7030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallLowDrop9x0 (hi : Raw.index H≤6) (hz6 : ((D1122 H))=0) (hz7 : ((D0222 H))=0) (hz8 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr4002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^5 * T ((Dr4002 H))) =
    (360*z^5) * T (iter 0 2 ((D1122 H))) +
    (160*z^5) * T (iter 0 2 ((D0222 H))) +
    (40*z^5) * T (iter 0 1 ((Dr0410 H))) +
    (-14*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (-40*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    (90*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-2*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-60*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (14*z^4) * (Dr5100 (T H)) +
    (-5*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (20*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (-70*z^3) * (Dr4200 (T H)) +
    (60*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (7*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    12*z^1*T (Dr5100 H) +
    5*z^0*T (Dr4200 H) +
    -12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr4011 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4020 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallLowDrop10x0 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0) (hz7 : ((D0222 H))=0) (hz8 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr5002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=2772) (by decide) (by decide))
  have eq : (2772:Form k) * (z^6 * T ((Dr5002 H))) =
    (-21*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (2310*z^6) * T (iter 0 3 ((D1122 H))) +
    (770*z^6) * T (iter 0 3 ((D0222 H))) +
    (385*z^6) * T (iter 0 2 ((Dr0410 H))) +
    (-49*z^2) * (Dr6001 (T H)) +
    (15*z^5) * (Dr7000 (T H)) +
    (-154*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (336*z^1) * (Dr5101 (T H)) +
    (-35*z^4) * (Dr6100 (T H)) +
    (-210*z^0) * (Dr4201 (T H)) +
    (-35*z^0) * (Dr2500 (T H)) +
    (77*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-70*z^3) * (Dr5200 (T H)) +
    (105*z^1) * (Dr3400 (T H)) + z^10 * (20*z^2*T (Dr7000 H) +
    49*z^1*T (Dr6100 H) +
    35*z^0*T (Dr5200 H) +
    -28*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5011 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5020 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallLowDrop11x0 (hi : Raw.index H≤6) (hz5 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz6 : ((D1122 H))=0) (hz7 : ((D0222 H))=0) (hz8 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr6002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^7 * T ((Dr6002 H))) =
    (14*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (2940*z^7) * T (iter 0 4 ((D1122 H))) +
    (756*z^7) * T (iter 0 4 ((D0222 H))) +
    (630*z^7) * T (iter 0 3 ((Dr0410 H))) +
    (-144*z^2) * (Dr7001 (T H)) +
    (-7*z^5) * (Dr8000 (T H)) +
    (-140*z^0) * (Dr6011 (T H)) +
    (560*z^1) * (Dr6101 (T H)) +
    (180*z^4) * (Dr7100 (T H)) +
    (-336*z^0) * (Dr5201 (T H)) +
    (70*z^1) * (Dr6020 (T H)) +
    (-560*z^3) * (Dr6200 (T H)) +
    (-28*z^0) * (Dr3500 (T H)) +
    (392*z^2) * (Dr5300 (T H)) + z^11 * (13*z^2*T (Dr8000 H) +
    28*z^1*T (Dr7100 H) +
    14*z^0*T (Dr6200 H) +
    -32*z^0*T (Dr7010 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000023 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6011 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6020 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=180) (by decide) (by decide))
  have eq : (180:Form k) * (z^8 * T ((Dr8220 H))) =
    (-210*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (840*z^8) * T (iter 0 0 ((Dr7410 H))) +
    (1*z^0) * (DrA200 (T H)) + z^9 * (-1*z^5*T (DrC000 H) +
    -10*z^4*T (DrB100 H) +
    -45*z^3*T (DrA200 H) +
    -120*z^2*T (Dr9300 H) +
    -210*z^1*T (Dr8400 H) +
    -252*z^0*T (Dr7500 H) +
    4*z^3*T (DrB010 H) +
    40*z^2*T (DrA110 H) +
    180*z^1*T (Dr9210 H) +
    480*z^0*T (Dr8310 H) +
    -4*z^1*T (DrA020 H) +
    -40*z^0*T (Dr9120 H)) := by
    rw [expand000000000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (PrA200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop3x1 (hi : Raw.index H≤6) (hz2 : ((Dr9220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-9) ∣ T (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=9)
  apply strip_unit (small_unit (n:=20) (by decide) (by decide))
  have eq : (20:Form k) * (z^9 * T (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))) =
    (714*z^9) * T (iter 0 1 ((Dr5600 H))) +
    (12*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))))))) +
    (-24*z^2) * (DrB100 (T H)) +
    (27*z^1) * (DrA200 (T H)) +
    (-10*z^0) * (Dr9300 (T H)) + z^11 * (-5*z^4*T (DrC000 H) +
    -48*z^3*T (DrB100 H) +
    -195*z^2*T (DrA200 H) +
    -420*z^1*T (Dr9300 H) +
    -450*z^0*T (Dr8400 H) +
    12*z^1*T (DrA110 H) +
    60*z^0*T (Dr9210 H) +
    12*z^0*T (DrA020 H)) := by
    rw [expand000000000003 α β hi,expand000000000001 α β hi,expand000000000011 α β hi,expand000000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))))))))) _)) (dvdRight (PrB100 h₀) _)) (dvdRight (PrA200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop5x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=42) (by decide) (by decide))
  have eq : (42:Form k) * (z^7 * T ((Dr4600 H))) =
    (-2*z^0) * (Dr9001 (T H)) +
    (1*z^3) * (DrA000 (T H)) + z^9 * (1*z^4*T (DrA000 H) +
    8*z^3*T (Dr9100 H) +
    27*z^2*T (Dr8200 H) +
    48*z^1*T (Dr7300 H) +
    42*z^0*T (Dr6400 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr9001 h₀) _) (dvdRight (PrA000 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop5x1 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5600 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop5x2 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6600 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5600 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop5x3 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7600 H))) =
    (1*z^7) * T (iter 0 2 ((Dr5600 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop6x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^8 * T ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) =
    (14*z^1) * (Dr9001 (T H)) +
    (31*z^4) * (DrA000 (T H)) +
    (-18*z^0) * (Dr8101 (T H)) +
    (-154*z^3) * (Dr9100 (T H)) +
    (252*z^2) * (Dr8200 (T H)) +
    (-168*z^1) * (Dr7300 (T H)) +
    (42*z^0) * (Dr6400 (T H)) + z^11 * (1*z^3*T (DrA000 H) +
    2*z^2*T (Dr9100 H) +
    -9*z^1*T (Dr8200 H) +
    -24*z^0*T (Dr7300 H) +
    -8*z^1*T (Dr9010 H) +
    -36*z^0*T (Dr8110 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr9001 h₀) _) (dvdRight (PrA000 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr9100 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdRight (Pr6400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop6x2 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz3 : ((Dr8220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-9) ∣ T ((Dr6600 H) + 6 * (Dr7410 H) + 6 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=9)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^9 * T ((Dr6600 H) + 6 * (Dr7410 H) + 6 * (Dr8220 H))) =
    (1*z^9) * T (iter 0 1 ((Dr5600 H))) +
    (6*z^9) * T (iter 0 0 ((Dr7410 H))) +
    (6*z^9) * T (iter 0 0 ((Dr8220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop6x3 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz2 : ((Dr9220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-9) ∣ T ((Dr7600 H) + 6 * (Dr8410 H) + 6 * (Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=9)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^9 * T ((Dr7600 H) + 6 * (Dr8410 H) + 6 * (Dr9220 H))) =
    (1*z^9) * T (iter 0 2 ((Dr5600 H))) +
    (6*z^9) * T (iter 0 1 ((Dr7410 H))) +
    (6*z^9) * T (iter 0 0 ((Dr9220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop7x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=168) (by decide) (by decide))
  have eq : (168:Form k) * (z^7 * T (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) =
    (54*z^1) * (Dr8001 (T H)) +
    (85*z^4) * (Dr9000 (T H)) +
    (-72*z^0) * (Dr7101 (T H)) +
    (-450*z^3) * (Dr8100 (T H)) +
    (756*z^2) * (Dr7200 (T H)) +
    (-504*z^1) * (Dr6300 (T H)) +
    (126*z^0) * (Dr5400 (T H)) + z^10 * (5*z^3*T (Dr9000 H) +
    9*z^2*T (Dr8100 H) +
    -36*z^1*T (Dr7200 H) +
    -84*z^0*T (Dr6300 H) +
    -36*z^1*T (Dr8010 H) +
    -144*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr8001 h₀) _) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr5400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop7x3 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz3 : ((Dr8220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^9 * T (2 * (Dr6600 H) + 15 * (Dr7410 H) + 18 * (Dr8220 H))) =
    (2*z^9) * T (iter 0 1 ((Dr5600 H))) +
    (15*z^9) * T (iter 0 0 ((Dr7410 H))) +
    (18*z^9) * T (iter 0 0 ((Dr8220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop7x4 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz2 : ((Dr9220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (2 * (Dr7600 H) + 15 * (Dr8410 H) + 18 * (Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=9)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^9 * T (2 * (Dr7600 H) + 15 * (Dr8410 H) + 18 * (Dr9220 H))) =
    (2*z^9) * T (iter 0 2 ((Dr5600 H))) +
    (15*z^9) * T (iter 0 1 ((Dr7410 H))) +
    (18*z^9) * T (iter 0 0 ((Dr9220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop8x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) =
    (63*z^2) * (Dr6001 (T H)) +
    (20*z^5) * (Dr7000 (T H)) +
    (-168*z^1) * (Dr5101 (T H)) +
    (-175*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (Dr4201 (T H)) +
    (-21*z^0) * (Dr2500 (T H)) +
    (420*z^3) * (Dr5200 (T H)) +
    (140*z^1) * (Dr3400 (T H)) +
    (-385*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) + z^10 * (1*z^2*T (Dr7000 H) +
    14*z^1*T (Dr6100 H) +
    21*z^0*T (Dr5200 H) +
    14*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop8x3 (hi : Raw.index H≤6) (hz5 : ((Dr4600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^8 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H) + 10 * (Dr7030 H))) =
    (-1508*z^8) * T (iter 0 0 ((Dr4600 H))) +
    (3180*z^8) * T (iter 0 0 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (-1100*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (20*z^1) * (Dr9001 (T H)) +
    (-135*z^0) * (Dr8101 (T H)) +
    (105*z^2) * (Dr8200 (T H)) +
    (-40*z^1) * (Dr7300 (T H)) + z^10 * (50*z^4*T (DrA000 H) +
    340*z^3*T (Dr9100 H) +
    960*z^2*T (Dr8200 H) +
    1400*z^1*T (Dr7300 H) +
    980*z^0*T (Dr6400 H) +
    -90*z^2*T (Dr9010 H) +
    -480*z^1*T (Dr8110 H) +
    -840*z^0*T (Dr7210 H) +
    60*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000013 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr9001 h₀) _)) (dvdRight (Pr8101 h₀) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop8x4 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^8 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H) + 10 * (Dr8030 H))) =
    (2196*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (-1080*z^8) * T (iter 0 1 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (300*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (55*z^0) * (DrA001 (T H)) +
    (-105*z^2) * (DrA100 (T H)) +
    (120*z^1) * (Dr9200 (T H)) +
    (-45*z^0) * (Dr8300 (T H)) + z^10 * (-25*z^4*T (DrB000 H) +
    -220*z^3*T (DrA100 H) +
    -810*z^2*T (Dr9200 H) +
    -1560*z^1*T (Dr8300 H) +
    -1470*z^0*T (Dr7400 H) +
    60*z^1*T (Dr9110 H) +
    270*z^0*T (Dr8210 H) +
    60*z^0*T (Dr9020 H)) := by
    rw [expand00000000003 α β hi,expand00000000001 α β hi,expand00000000011 α β hi,expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (PrA001 h₀) _)) (dvdRight (PrA100 h₀) _)) (dvdRight (Pr9200 h₀) _)) (dvdRight (Pr8300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop8x5 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz3 : ((Dr8220 H))=0) (hz4 : (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^8 * T ((Dr6600 H) + 15 * (Dr7410 H) + 30 * (Dr8220 H) + 10 * (Dr9030 H))) =
    (2*z^8) * T (iter 0 1 ((Dr5600 H))) +
    (-150*z^8) * T (iter 0 0 ((Dr7410 H))) +
    (-75*z^8) * T (iter 0 0 ((Dr8220 H))) +
    (5*z^8) * T (iter 0 0 (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop8x6 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz1 : ((Dr7410 H))=0) (hz2 : ((Dr9220 H))=0) (hz4 : (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((Dr7600 H) + 15 * (Dr8410 H) + 30 * (Dr9220 H) + 10 * (DrA030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=2) (by decide) (by decide))
  have eq : (2:Form k) * (z^8 * T ((Dr7600 H) + 15 * (Dr8410 H) + 30 * (Dr9220 H) + 10 * (DrA030 H))) =
    (2*z^8) * T (iter 0 2 ((Dr5600 H))) +
    (-150*z^8) * T (iter 0 1 ((Dr7410 H))) +
    (-75*z^8) * T (iter 0 0 ((Dr9220 H))) +
    (5*z^8) * T (iter 0 1 (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop9x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=4)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^4 * T ((D1122 H))) =
    (1*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-2*z^3) * (D0111 (T H)) +
    (1*z^0) * (D1122 (T H)) +
    (1*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (1*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (D0122 (T H)) +
    (4*z^2) * (D0112 (T H)) +
    (-2*z^3) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^11 * (0) := by
    rw [expand1111 α β hi,expand1112 α β hi,expand0111 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P1111 h₀) _) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P1122 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdRight (P0012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop9x5 (hi : Raw.index H≤6) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^8 * T ((Dr5220 H))) =
    (-1008*z^8) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (112*z^8) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (66*z^2) * (Dr8001 (T H)) +
    (404*z^5) * (Dr9000 (T H)) +
    (240*z^1) * (Dr7101 (T H)) +
    (-1845*z^4) * (Dr8100 (T H)) +
    (-420*z^0) * (Dr6201 (T H)) +
    (2520*z^3) * (Dr7200 (T H)) +
    (-1120*z^2) * (Dr6300 (T H)) +
    (126*z^0) * (Dr4500 (T H)) + z^11 * (29*z^3*T (Dr9000 H) +
    12*z^2*T (Dr8100 H) +
    -348*z^1*T (Dr7200 H) +
    -616*z^0*T (Dr6300 H) +
    -270*z^1*T (Dr8010 H) +
    -960*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000113 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000011111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr6201 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (Pr4500 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop9x6 (hi : Raw.index H≤6) (hz5 : ((Dr4600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=6) (by decide) (by decide))
  have eq : (6:Form k) * (z^8 * T ((Dr6220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr4600 H))) +
    (-5*z^8) * T (iter 0 0 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (2*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop9x7 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=6) (by decide) (by decide))
  have eq : (6:Form k) * (z^8 * T ((Dr7220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (-5*z^8) * T (iter 0 1 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (2*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop9x8 (hi : Raw.index H≤6) (hz3 : ((Dr8220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr8220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr8220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr8220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop9x9 (hi : Raw.index H≤6) (hz2 : ((Dr9220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr9220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T ((Dr9220 H))) =
    (1*z^8) * T (iter 0 0 ((Dr9220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-4) ∣ T ((D0222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=4)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^4 * T ((D0222 H))) =
    (1*z^0) * (D0222 (T H)) +
    (-1*z^3) * (D0111 (T H)) +
    (-3*z^1) * (D0122 (T H)) +
    (3*z^2) * (D0112 (T H)) + z^11 * (0) := by
    rw [expand0222 α β hi,expand0111 α β hi,expand0122 α β hi,expand0112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P0222 h₀) _) (dvdRight (P0111 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x5 (hi : Raw.index H≤6) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz9 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^8 * T ((Dr6030 H))) =
    (-84*z^8) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (56*z^8) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-168*z^8) * T (iter 0 5 ((D1122 H))) +
    (-39*z^2) * (Dr8001 (T H)) +
    (20*z^5) * (Dr9000 (T H)) +
    (120*z^1) * (Dr7101 (T H)) +
    (-45*z^4) * (Dr8100 (T H)) +
    (-84*z^0) * (Dr6201 (T H)) +
    (28*z^2) * (Dr6300 (T H)) + z^11 * (-12*z^2*T (Dr8100 H) +
    -48*z^1*T (Dr7200 H) +
    -56*z^0*T (Dr6300 H) +
    -18*z^1*T (Dr8010 H) +
    -48*z^0*T (Dr7110 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000113 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr9000 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr6201 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x6 (hi : Raw.index H≤6) (hz5 : ((Dr4600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^8 * T ((Dr7030 H))) =
    (-1*z^8) * T (iter 0 0 ((Dr4600 H))) +
    (10*z^8) * T (iter 0 0 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (-5*z^8) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (1*z^8) * T (iter 0 3 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x7 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^8 * T ((Dr8030 H))) =
    (-1*z^8) * T (iter 0 0 ((Dr5600 H))) +
    (10*z^8) * T (iter 0 1 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (-5*z^8) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (1*z^8) * T (iter 0 4 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x8 (hi : Raw.index H≤6) (hz1 : ((Dr7410 H))=0) (hz3 : ((Dr8220 H))=0) (hz4 : (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((Dr9030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^8 * T ((Dr9030 H))) =
    (-36*z^8) * T (iter 0 0 ((Dr7410 H))) +
    (-27*z^8) * T (iter 0 0 ((Dr8220 H))) +
    (1*z^8) * T (iter 0 0 (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop10x9 (hi : Raw.index H≤6) (hz1 : ((Dr7410 H))=0) (hz2 : ((Dr9220 H))=0) (hz4 : (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-8) ∣ T ((DrA030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=8)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^8 * T ((DrA030 H))) =
    (-36*z^8) * T (iter 0 1 ((Dr7410 H))) +
    (-27*z^8) * T (iter 0 0 ((Dr9220 H))) +
    (1*z^8) * T (iter 0 1 (36 * (Dr7410 H) + 27 * (Dr8220 H) + 4 * (Dr9030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x0 (hi : Raw.index H≤6) (hz9 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-5) ∣ T ((Dr0410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=5)
  apply strip_unit (small_unit (n:=20) (by decide) (by decide))
  have eq : (20:Form k) * (z^5 * T ((Dr0410 H))) =
    (240*z^5) * T (iter 0 1 ((D1122 H))) +
    (10*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    (-5*z^3) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-14*z^1) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (20*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (-60*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))) +
    (60*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
    (-90*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))) +
    (15*z^0) * (Dr0410 (T H)) +
    (10*z^2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (15*z^4) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
    (-10*z^5) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) +
    (10*z^0) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 (T H)))))) +
    (60*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 (T H)))))) +
    (20*z^3) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
    (-10*z^4) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) + z^11 * (-1*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00111 α β hi,expand00011 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr3002 h₀) _)) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1220 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x3 (hi : Raw.index H≤6) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz9 : ((D1122 H))=0) (hz10 : ((D0222 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=560) (by decide) (by decide))
  have eq : (560:Form k) * (z^7 * T ((Dr3410 H))) =
    (112*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-1680*z^7) * T (iter 0 4 ((D1122 H))) +
    (-672*z^7) * T (iter 0 4 ((D0222 H))) +
    (-112*z^2) * (Dr7001 (T H)) +
    (-61*z^5) * (Dr8000 (T H)) +
    (280*z^1) * (Dr6101 (T H)) +
    (440*z^4) * (Dr7100 (T H)) +
    (-168*z^0) * (Dr5201 (T H)) +
    (-980*z^3) * (Dr6200 (T H)) +
    (56*z^0) * (Dr3500 (T H)) +
    (896*z^2) * (Dr5300 (T H)) +
    (-350*z^1) * (Dr4400 (T H)) + z^11 * (-1*z^2*T (Dr8000 H) +
    -16*z^1*T (Dr7100 H) +
    -28*z^0*T (Dr6200 H) +
    -16*z^0*T (Dr7010 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x4 (hi : Raw.index H≤6) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz9 : ((D1122 H))=0) (hz10 : ((D0222 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^7 * T ((Dr4410 H))) =
    (-1*z^7) * T (iter 0 0 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) +
    (2*z^7) * T (iter 0 2 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (-42*z^7) * T (iter 0 5 ((D1122 H))) +
    (-20*z^7) * T (iter 0 5 ((D0222 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x5 (hi : Raw.index H≤6) (hz5 : ((Dr4600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^7 * T ((Dr5410 H))) =
    (-1*z^7) * T (iter 0 0 ((Dr4600 H))) +
    (3*z^7) * T (iter 0 0 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (-1*z^7) * T (iter 0 1 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x6 (hi : Raw.index H≤6) (hz0 : ((Dr5600 H))=0) (hz6 : ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))=0) (hz7 : (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=3) (by decide) (by decide))
  have eq : (3:Form k) * (z^7 * T ((Dr6410 H))) =
    (-1*z^7) * T (iter 0 0 ((Dr5600 H))) +
    (3*z^7) * T (iter 0 1 ((Dr4600 H) + 6 * (Dr5410 H) + 6 * (Dr6220 H))) +
    (-1*z^7) * T (iter 0 2 (2 * (Dr3600 H) + 15 * (Dr4410 H) + 18 * (Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x7 (hi : Raw.index H≤6) (hz1 : ((Dr7410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr7410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7410 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7410 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop11x8 (hi : Raw.index H≤6) (hz1 : ((Dr7410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr8410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8410 H))) =
    (1*z^7) * T (iter 0 1 ((Dr7410 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem tallHighDrop12x0 (hi : Raw.index H≤6) (hz9 : ((D1122 H))=0) (hz10 : ((D0222 H))=0) (hz11 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr4002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^5 * T ((Dr4002 H))) =
    (360*z^5) * T (iter 0 2 ((D1122 H))) +
    (160*z^5) * T (iter 0 2 ((D0222 H))) +
    (40*z^5) * T (iter 0 1 ((Dr0410 H))) +
    (-14*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (-40*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H))))))) +
    (90*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-2*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-60*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (14*z^4) * (Dr5100 (T H)) +
    (-5*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (20*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (-70*z^3) * (Dr4200 (T H)) +
    (60*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (7*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
    12*z^1*T (Dr5100 H) +
    5*z^0*T (Dr4200 H) +
    -12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) := by
    rw [expand000003 α β hi,expand000023 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr4011 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4020 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem tallHighDrop13x0 (hi : Raw.index H≤6) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz9 : ((D1122 H))=0) (hz10 : ((D0222 H))=0) (hz11 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr5002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=2772) (by decide) (by decide))
  have eq : (2772:Form k) * (z^6 * T ((Dr5002 H))) =
    (-21*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (2310*z^6) * T (iter 0 3 ((D1122 H))) +
    (770*z^6) * T (iter 0 3 ((D0222 H))) +
    (385*z^6) * T (iter 0 2 ((Dr0410 H))) +
    (-49*z^2) * (Dr6001 (T H)) +
    (15*z^5) * (Dr7000 (T H)) +
    (-154*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (336*z^1) * (Dr5101 (T H)) +
    (-35*z^4) * (Dr6100 (T H)) +
    (-210*z^0) * (Dr4201 (T H)) +
    (-35*z^0) * (Dr2500 (T H)) +
    (77*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-70*z^3) * (Dr5200 (T H)) +
    (105*z^1) * (Dr3400 (T H)) + z^10 * (20*z^2*T (Dr7000 H) +
    49*z^1*T (Dr6100 H) +
    35*z^0*T (Dr5200 H) +
    -28*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5011 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5020 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem tallHighDrop14x0 (hi : Raw.index H≤6) (hz8 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))=0) (hz9 : ((D1122 H))=0) (hz10 : ((D0222 H))=0) (hz11 : ((Dr0410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr6002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^7 * T ((Dr6002 H))) =
    (14*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H) + 10 * (Dr4030 H))) +
    (2940*z^7) * T (iter 0 4 ((D1122 H))) +
    (756*z^7) * T (iter 0 4 ((D0222 H))) +
    (630*z^7) * T (iter 0 3 ((Dr0410 H))) +
    (-144*z^2) * (Dr7001 (T H)) +
    (-7*z^5) * (Dr8000 (T H)) +
    (-140*z^0) * (Dr6011 (T H)) +
    (560*z^1) * (Dr6101 (T H)) +
    (180*z^4) * (Dr7100 (T H)) +
    (-336*z^0) * (Dr5201 (T H)) +
    (70*z^1) * (Dr6020 (T H)) +
    (-560*z^3) * (Dr6200 (T H)) +
    (-28*z^0) * (Dr3500 (T H)) +
    (392*z^2) * (Dr5300 (T H)) + z^11 * (13*z^2*T (Dr8000 H) +
    28*z^1*T (Dr7100 H) +
    14*z^0*T (Dr6200 H) +
    -32*z^0*T (Dr7010 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000023 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000113 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00011111 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6011 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr5201 h₀) _)) (dvdRight (Pr6020 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr3500 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv
local notation "slopeStep" => weightedTotalDegree_pderiv_le_sub
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Dr9220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))))
local notation "Dr9030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr7410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))
local notation "D33" q:max => pd 3 (pd 3 q)



open Bevel
variable {F G : Form k}
open Contact.Triple.QuadCut
structure TallStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤13-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem TallStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤13) : TallStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem TallStep.step (h : TallStep H F n w) (i : Coord) : TallStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega

theorem TallStep.base (h : TallStep H F (n+3) 0) : QBase H F (n+3) := by
  refine ⟨full_box.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
  intro P d hp hn
  have hh := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  exact (Nat.add_le_add_right (read_degree hp F) _).trans hh


theorem TallStep.stop {F : Form k} (h : TallStep H F 13 0) : pd 0 F = 0 := by
  have hd := (degreeOf_le_totalDegree F 0).trans h.size
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem tall_after {F : Form k} (h : iter 0 n F=0) (hj : n≤j) : iter 0 j F=0 := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [iter_more,ih,map_zero]


theorem Trace.tallLow (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤13) (hs : topSlope H≤16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1760000)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1805000)
    (hq11 : (∑ i,(11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) < 2026000)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (D33 H))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (D33 H))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 11 - 7) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 6 (D33 H))) := by
  have hz0 : ((Dr5600 H))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (Dr4600 H) 0).trans (slope_range _).1
    have ht1 := slopeStep Bevel.slope 0 (Dr3600 H)
    have ht2 := slopeStep Bevel.slope 0 (Dr2600 H)
    have ht3 := slopeStep Bevel.slope 0 (Dr1600 H)
    have ht4 := slopeStep Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht5 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht6 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht7 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht8 := slopeStep Bevel.slope 1 (pd 1 (pd 1 H))
    have ht9 := slopeStep Bevel.slope 1 (pd 1 H)
    have ht10 := slopeStep Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((Dr9220 H))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (Dr8220 H) 0).trans (slope_range _).1
    have ht1 := slopeStep Bevel.slope 0 (Dr7220 H)
    have ht2 := slopeStep Bevel.slope 0 (Dr6220 H)
    have ht3 := slopeStep Bevel.slope 0 (Dr5220 H)
    have ht4 := slopeStep Bevel.slope 0 (Dr4220 H)
    have ht5 := slopeStep Bevel.slope 0 (Dr3220 H)
    have ht6 := slopeStep Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))
    have ht7 := slopeStep Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))
    have ht8 := slopeStep Bevel.slope 0 (D1122 H)
    have ht9 := slopeStep Bevel.slope 1 (pd 1 (pd 2 (pd 2 H)))
    have ht10 := slopeStep Bevel.slope 1 (pd 2 (pd 2 H))
    have ht11 := slopeStep Bevel.slope 2 (pd 2 H)
    have ht12 := slopeStep Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((7) * (Dr6410 H) + (6) * (Dr7220 H) + (Dr8030 H))=0 := by
    by_contra hn
    have hx : QBase H ((7) * (Dr6410 H) + (6) * (Dr7220 H) + (Dr8030 H)) 11 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=8) ((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)).times 7).plus ((TallStep.base (n:=8) ((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 6)).plus (TallStep.base (n:=8) ((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)))
    have hv := τ.collectWide g hh hu hx hn 10 8 2 (by decide) (μ:=μ)
      (fun i => tallLowDrop2x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        rw [show min (μ i) 10 - 8 - 2=0 by omega,pow_zero];exact one_dvd _)
    have ht := τ.tight
    omega
  have hz3 : ((21) * (Dr5410 H) + (21) * (Dr6220 H) + (4) * (Dr7030 H))=0 := by
    by_contra hn
    have hx : QBase H ((21) * (Dr5410 H) + (21) * (Dr6220 H) + (4) * (Dr7030 H)) 10 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 21).plus ((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)).times 21)).plus ((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 9 7 1 (by decide) (μ:=μ)
      (fun i => tallLowDrop3x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop3x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((21) * (Dr5410 H) + (21) * (Dr6220 H) + (4) * (Dr7030 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop3x2 _ _ hu.le hz0 hz2 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop3x3 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz4 : ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H)) 9 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 2).plus ((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).times 15)).plus ((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 10 7 2 (by decide) (μ:=μ)
      (fun i => tallLowDrop4x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop4x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop4x3 _ _ hu.le hz0 hz2 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop4x4 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz5 : ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H)) 7 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 2 (by decide) (μ:=μ)
      (fun i => tallLowDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop5x3 _ _ hu.le hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop5x4 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop5x5 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop5x6 _ _ hu.le hz0 hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((D1122 H))=0 := by
    by_contra hn
    have hx : QBase H ((D1122 H)) 4 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=1) (((((TallStep.start hu hb).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 11 4 4 (by decide) (μ:=μ)
      (fun i => tallLowDrop6x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop6x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((D1122 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop6x5 _ _ hu.le hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop6x6 _ _ hu.le hz3 hz4 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop6x7 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop6x8 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop6x9 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((D0222 H))=0 := by
    by_contra hn
    have hx : QBase H ((D0222 H)) 4 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=1) (((((TallStep.start hu hb).step 2).step 2).step 2).step 0))
    have hv := τ.collectWide g hh hu hx hn 11 4 4 (by decide) (μ:=μ)
      (fun i => tallLowDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((D0222 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop7x5 _ _ hu.le hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop7x6 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop7x7 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop7x8 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop7x9 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((Dr0410 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr0410 H)) 5 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=2) ((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 11 5 2 (by decide) (μ:=μ)
      (fun i => tallLowDrop8x0 _ _ hu.le hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallLowDrop8x0 _ _ hu.le hz6 (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((Dr0410 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x3 _ _ hu.le hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x4 _ _ hu.le hz4 hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x5 _ _ hu.le hz3 hz4 hz5 hz6 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x6 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x7 _ _ hu.le hz0 hz2 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallLowDrop8x8 _ _ hu.le hz1 hz2 hz3 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => tallLowDrop9x0 _ _ hu.le hz6 hz7 hz8 (hp i).divides, fun i => tallLowDrop10x0 _ _ hu.le hz5 hz6 hz7 hz8 (hp i).divides, fun i => tallLowDrop11x0 _ _ hu.le hz5 hz6 hz7 hz8 (hp i).divides⟩

theorem Trace.tallHigh (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤13) (hs : topSlope H≤16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1800000)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1805000)
    (hq11 : (∑ i,(11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) < 2023412)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 5) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 4 (D33 H))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 10 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (D33 H))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 11 - 7) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 6 (D33 H))) := by
  have hz0 : ((Dr5600 H))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (Dr4600 H) 0).trans (slope_range _).1
    have ht1 := slopeStep Bevel.slope 0 (Dr3600 H)
    have ht2 := slopeStep Bevel.slope 0 (Dr2600 H)
    have ht3 := slopeStep Bevel.slope 0 (Dr1600 H)
    have ht4 := slopeStep Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht5 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht6 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht7 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht8 := slopeStep Bevel.slope 1 (pd 1 (pd 1 H))
    have ht9 := slopeStep Bevel.slope 1 (pd 1 H)
    have ht10 := slopeStep Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((Dr7410 H))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (Dr6410 H) 0).trans (slope_range _).1
    have ht1 := slopeStep Bevel.slope 0 (Dr5410 H)
    have ht2 := slopeStep Bevel.slope 0 (Dr4410 H)
    have ht3 := slopeStep Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht4 := slopeStep Bevel.slope 0 (Dr2410 H)
    have ht5 := slopeStep Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht6 := slopeStep Bevel.slope 0 (Dr0410 H)
    have ht7 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht8 := slopeStep Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht9 := slopeStep Bevel.slope 1 (pd 1 (pd 2 H))
    have ht10 := slopeStep Bevel.slope 1 (pd 2 H)
    have ht11 := slopeStep Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((Dr9220 H))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (Dr8220 H) 0).trans (slope_range _).1
    have ht1 := slopeStep Bevel.slope 0 (Dr7220 H)
    have ht2 := slopeStep Bevel.slope 0 (Dr6220 H)
    have ht3 := slopeStep Bevel.slope 0 (Dr5220 H)
    have ht4 := slopeStep Bevel.slope 0 (Dr4220 H)
    have ht5 := slopeStep Bevel.slope 0 (Dr3220 H)
    have ht6 := slopeStep Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))
    have ht7 := slopeStep Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))
    have ht8 := slopeStep Bevel.slope 0 (D1122 H)
    have ht9 := slopeStep Bevel.slope 1 (pd 1 (pd 2 (pd 2 H)))
    have ht10 := slopeStep Bevel.slope 1 (pd 2 (pd 2 H))
    have ht11 := slopeStep Bevel.slope 2 (pd 2 H)
    have ht12 := slopeStep Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz3 : ((Dr8220 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr8220 H)) 12 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=9) (((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => tallHighDrop3x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop3x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((Dr8220 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop3x1 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz4 : ((36) * (Dr7410 H) + (27) * (Dr8220 H) + (4) * (Dr9030 H))=0 := by
    by_contra hn
    have hx : QBase H ((36) * (Dr7410 H) + (27) * (Dr8220 H) + (4) * (Dr9030 H)) 12 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=9) (((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 36).plus ((TallStep.base (n:=9) (((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 27)).plus ((TallStep.base (n:=9) (((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 11 9 1 (by decide) (μ:=μ)
      (fun i => tallHighDrop4x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop4x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((36) * (Dr7410 H) + (27) * (Dr8220 H) + (4) * (Dr9030 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz5 : ((Dr4600 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr4600 H)) 10 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => tallHighDrop5x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop5x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((Dr4600 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop5x1 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop5x2 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop5x3 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((Dr4600 H) + (6) * (Dr5410 H) + (6) * (Dr6220 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr4600 H) + (6) * (Dr5410 H) + (6) * (Dr6220 H)) 10 := by
      simpa only [natLiteral,neg_mul] using (((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).plus ((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 6)).plus ((TallStep.base (n:=7) (((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)).times 6))
    have hv := τ.collectWide g hh hu hx hn 11 8 1 (by decide) (μ:=μ)
      (fun i => tallHighDrop6x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop6x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((Dr4600 H) + (6) * (Dr5410 H) + (6) * (Dr6220 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop6x2 _ _ hu.le hz0 hz1 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop6x3 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H)) 9 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0)).times 2).plus ((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)).times 15)).plus ((TallStep.base (n:=6) ((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 10 7 2 (by decide) (μ:=μ)
      (fun i => tallHighDrop7x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop7x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((2) * (Dr3600 H) + (15) * (Dr4410 H) + (18) * (Dr5220 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop7x3 _ _ hu.le hz0 hz1 hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop7x4 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H)) 7 := by
      simpa only [natLiteral,neg_mul] using ((((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30)).plus ((TallStep.base (n:=4) ((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0)).times 10))
    have hv := τ.collectWide g hh hu hx hn 10 6 2 (by decide) (μ:=μ)
      (fun i => tallHighDrop8x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop8x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((Dr1600 H) + (15) * (Dr2410 H) + (30) * (Dr3220 H) + (10) * (Dr4030 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop8x3 _ _ hu.le hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop8x4 _ _ hu.le hz0 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop8x5 _ _ hu.le hz0 hz1 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop8x6 _ _ hu.le hz0 hz1 hz2 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((D1122 H))=0 := by
    by_contra hn
    have hx : QBase H ((D1122 H)) 4 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=1) (((((TallStep.start hu hb).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 11 4 4 (by decide) (μ:=μ)
      (fun i => tallHighDrop9x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop9x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((D1122 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop9x5 _ _ hu.le hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop9x6 _ _ hu.le hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop9x7 _ _ hu.le hz0 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop9x8 _ _ hu.le hz3 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop9x9 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((D0222 H))=0 := by
    by_contra hn
    have hx : QBase H ((D0222 H)) 4 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=1) (((((TallStep.start hu hb).step 2).step 2).step 2).step 0))
    have hv := τ.collectWide g hh hu hx hn 11 4 4 (by decide) (μ:=μ)
      (fun i => tallHighDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 10≤t
        · have he : iter 0 10 ((D0222 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤9 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop10x5 _ _ hu.le hz7 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop10x6 _ _ hu.le hz5 hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop10x7 _ _ hu.le hz0 hz6 hz7 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop10x8 _ _ hu.le hz1 hz3 hz4 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop10x9 _ _ hu.le hz1 hz2 hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((Dr0410 H))=0 := by
    by_contra hn
    have hx : QBase H ((Dr0410 H)) 5 := by
      simpa only [natLiteral,neg_mul] using (TallStep.base (n:=2) ((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 11 5 2 (by decide) (μ:=μ)
      (fun i => tallHighDrop11x0 _ _ hu.le hz9 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (powDvd _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (tallHighDrop11x0 _ _ hu.le hz9 (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((Dr0410 H)) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,TallStep.stop ((((((((((((((TallStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [tall_after he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x3 _ _ hu.le hz8 hz9 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x4 _ _ hu.le hz7 hz8 hz9 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x5 _ _ hu.le hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x6 _ _ hu.le hz0 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x7 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using tallHighDrop11x8 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => tallHighDrop12x0 _ _ hu.le hz9 hz10 hz11 (hp i).divides, fun i => tallHighDrop13x0 _ _ hu.le hz8 hz9 hz10 hz11 (hp i).divides, fun i => tallHighDrop14x0 _ _ hu.le hz8 hz9 hz10 hz11 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger

theorem Trace.fibreTall (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 13) (hs : topSlope H ≤ 16)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1805000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    1800000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    (1785000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      2000000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∨
    (1770000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      2006000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∨
    (1760000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      2013000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∨
    (1747000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      2017500 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∨
    (1733000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∧
      2022000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree)) ∨
    2026000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
  by_cases h10 : 1805000 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree)
  · exact .inl h10
  right
  push Not at h10
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 11) g hh hu ht (by decide) hb
  have h0 := τ.tight
  have h1 : 1800000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2000000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallHigh g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1790937,9,1988923,11⟩) (by simp [nestedRates])
    change 1790937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      1988923+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  have h2 : 1785000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2006000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallHigh g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1775937,9,1994923,11⟩) (by simp [nestedRates])
    change 1775937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      1994923+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  have h3 : 1770000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2013000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallHigh g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1760937,9,2001923,11⟩) (by simp [nestedRates])
    change 1760937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      2001923+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  have h4 : 1760000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2017500 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallLow g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1750937,9,2006423,11⟩) (by simp [nestedRates])
    change 1750937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      2006423+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  have h5 : 1747000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2022000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallLow g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1737937,9,2010923,11⟩) (by simp [nestedRates])
    change 1737937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      2010923+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  have h6 : 1733000 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
      2026000 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
    by_contra! he
    obtain ⟨h9,h11⟩ := he
    obtain ⟨ha,hb',hc⟩ := τ.tallLow g hh hu hb hs hp (by omega) h10 (by omega)
    have hr := M.thirteen (grid_inj ρ) h0 (fibreNe hu ht)
      (fibrePeaks (a:=7) (p:=3) hu (by omega) hp ha)
      (fibrePeaks (a:=8) (p:=4) hu (by omega) hp hb')
      (fibrePeaks (a:=9) (p:=5) hu (by omega) hp hc)
      (s := ⟨1723937,9,2014923,11⟩) (by simp [nestedRates])
    change 1723937+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
      2014923+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
    omega
  rcases h1 with h1|h1
  · exact .inl h1
  right
  rcases h2 with h2|h2
  · exact .inl ⟨h2,h1⟩
  right
  rcases h3 with h3|h3
  · exact .inl ⟨h3,h2⟩
  right
  rcases h4 with h4|h4
  · exact .inl ⟨h4,h3⟩
  right
  rcases h5 with h5|h5
  · exact .inl ⟨h5,h4⟩
  right
  rcases h6 with h6|h6
  · exact .inl ⟨h6,h5⟩
  right
  exact h6

end Aster71.Swell
end
end
