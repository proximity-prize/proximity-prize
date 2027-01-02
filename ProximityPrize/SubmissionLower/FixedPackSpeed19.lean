import ProximityPrize.SubmissionLower.FixedRamp20
import ProximityPrize.SubmissionLower.FixedManyCombine19
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace aaa.aeP
open aaq Finset aaq.gT8
namespace gT7
open gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infix:50 " ≤ₙ " => Nat.ble
variable {G : gUy} {V E : giA} {p : gUx} {l j g B U : ℕ}
  {R S : gwX} {A : gjB} {Gr : gxo}
  {F : gxq} {wide : Bool} {mode flag a : ℕ}

def gUD : ℕ := 127814022044516774040373062802157061085971193340643470555698687039209829806878875129039615
def gUE : ℕ := 2304662248443294345808826303942803591316086365857739335229986814972935236937460856473814783

theorem gUD.pass : pass gUD 7619 3284 243501402260326 = true := by decide +kernel
theorem gUE.pass : pass gUE 540 235 187475410 = true := by decide +kernel

def gUi (E : giA) :=
  (1 ≤ₙ E.b0) && (1 ≤ₙ E.u0) &&
    ((3 *ₙ E.b1 +ₙ 1 ≤ₙ E.u0) || amB gUE E.b0 E.u0)

theorem gUi.sound {E : giA} (h : gUi E = true) : E.gT1 := by
  simp only [gUi,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
  exact ⟨h.1.1,h.1.2,h.2.imp_right (amB.sound gUE.pass)⟩

def asH (p : gUx) (E : giA) : Prop :=
  p.rate = 118023 ∧ 40*(E.b1-1) ≤ p.s ∧ 2*E.u1 ≤ p.v+5 ∧
    (p.f = 118023^2 ∨ (E.b1 ≤ 251 ∧ p.f = 7766500000 ∧ 0 < E.b0 ∧ 0 < E.u0 ∧
      amB gUD E.b0 E.u0 = true))
instance (p : gUx) (E : giA) : Decidable (asH p E) := by unfold asH; infer_instance

theorem asH.sound {p : gUx} {E : giA} (h : asH p E) : p.gw2 E := by
  obtain ⟨h₁,h₂,h₃,h⟩ := h
  refine ⟨h₁,h₂,h₃,h.imp_right ?_⟩
  rintro ⟨a,b,c,d,h⟩
  exact ⟨a,b,c,d,decide_eq_true (amB.sound gUD.pass h)⟩

def aeX (E : giA) (mode : ℕ) (p : gUx) (wide : Bool) : Bool :=
 if mode=0 then decide (gxo.accepts E mode p wide) else decide (asH p E)

theorem aeX.sound (h : aeX E mode p wide = true) : gxo.accepts E mode p wide := by
  unfold aeX at h
  split at h
  · exact of_decide_eq_true h
  obtain ⟨a,b,c,d⟩ := asH.sound (of_decide_eq_true h)
  refine .inr ⟨a,b,c,d.imp_right ?_⟩
  exact fun ⟨e,f,g⟩ => ⟨e,f,.inr g⟩

def page (F : gxq) (Gr : gxo) (V E : giA) (mode flag : ℕ)
    (p : gUx) (wide : Bool) : Bool :=
 aeX E mode p wide && gUA (F.gUF Gr V mode) E (Gr.ghY V E mode) p
    (gxo.lower E flag) (gxo.upper E mode flag)

def take (F : gxq) (Gr : gxo) (V E : giA) (mode a : ℕ) : Bool :=
  decide (Gr.permits mode (a%8) E) &&
  page F Gr V E mode (a%8) (gUx.aha E (Gr.ghY V E mode) a false) false &&
    (if (a >>> 3)%64 ≠ 0 then decide ((gUx.aha E (Gr.ghY V E mode) a false).rate = 118023)
      else page F Gr V E mode (a%8) (gUx.aha E (Gr.ghY V E mode) a true) true)

def run (F : gxq) (Gr : gxo) (V E : giA) (mode : ℕ) : gwS → Bool
  | .skip => if mode=0 then decide (Gr.skip V E mode) else gUi E
  | .pay a => gUd a fun n => take F Gr V E mode n
  | .fork top l r =>
    run F Gr V (E.giS top false) mode l && run F Gr V (E.giS top true) mode r

open gxo gxq
theorem page.sound (h : page F Gr V E mode flag p wide = true) :
    accepts E mode p wide ∧ gUA (F.gUF Gr V mode) E (Gr.ghY V E mode) p
       (lower E flag) (upper E mode flag) = true := by
  rw [page,Bool.and_eq_true] at h
  exact ⟨aeX.sound h.1,h.2⟩

theorem take.sound (h : take F Gr V E mode a = true) (wide : Bool) :
    Gr.permits mode (a%8) E ∧ ∃ p, accepts E mode p wide ∧
    gUA (F.gUF Gr V mode) E (Gr.ghY V E mode) p
      (lower E (a%8)) (upper E mode (a%8)) = true := by
  simp only [take,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hg,hh⟩,hf⟩ := h
  have hd := page.sound hh
  refine ⟨hg,?_⟩
  cases wide
  · exact ⟨_,hd⟩
  split at hf
  · refine ⟨gUx.aha E (Gr.ghY V E mode) a false,?_,hd.2⟩
    rcases hd.1 with ⟨hm,hf'|hn⟩|hc
    · have hr := of_decide_eq_true hf
      have := hf'.1
      omega
    · exact .inl ⟨hm,.inr hn⟩
    exact .inr hc
  exact ⟨_,page.sound hf⟩

theorem run.sound {s : gwS} {D W : ℕ} {t : ℚ} (h : run F Gr V E mode s = true)
    (hj : Gr.gx6 mode j g B U t) (he : E.has j g) (hv : V.has B U)
    (hv₀ : 0<V.b0) (hr : Gr.r ≤ D) (hw : Gr.w ≤ W) (wide : Bool) :
    F.fCz (F.gWy V mode) wide j g B U D W t := by
  induction s generalizing E with
  | skip =>
    rw [run] at h
    apply (hj.possible hv he _).elim
    split at h
    · exact of_decide_eq_true h
    rename_i hx
    rw [gxo.skip,if_neg hx]
    exact gUi.sound h
  | pay a =>
    rw [run,gUe] at h
    obtain ⟨hp,p,ha,hf⟩ := take.sound h wide
    have hpos : 0 < (Gr.ghY V E mode).b0 := by
      unfold gxo.ghY
      split <;> simp only [hv₀,lt_max_iff,true_or]
    have hs : 33*p.v ≤ p.s := by
      simp only [gUA,bmB,Bool.and_eq_true,Nat.ble_eq] at hf
      exact hf.1.1.1.1.1.1.1.2
    have hx : (F.gUF Gr V mode).fee.x ≤ 0 ∧ (F.gUF Gr V mode).fee.y ≤ 0 := by
      unfold gUF gWy
      split_ifs <;> simp [gxq.main,gxq.high,gxq.low]
    obtain ⟨μ,hμ,hf⟩ := gUA.pay hf hx (by unfold lower;split_ifs <;> exact ⟨rfl,rfl⟩)
      (by unfold gxo.upper;split_ifs <;> exact ⟨rfl,rfl⟩) he (hj.ghY hv he) hpos hr hw
      (hj.left he hp) (hj.right he _) (hj.ticket he ha hs)
    exact ⟨μ,hμ,plain hf⟩
  | fork top l r hl hr' =>
    simp only [run,Bool.and_eq_true] at h
    rcases he.giS top with hh|hh
    · exact hl h.1 hh
    exact hr' h.2 hh

/- The inexpensive test uses a certified lower-left grid point. If it
   cannot cover the amount then we still run the exact integer check. -/
def gridX (i : ℕ) := 36 +ₙ 18 *ₙ (i /ₙ 16)
def gridY (i : ℕ) := 24 +ₙ 8 *ₙ Nat.mod i 16
def gridCap (i : ℕ) := Nat.mod (Nat.shiftRight 0x8ad422ba28a0ba48971951e22c12d787e4707e1c39093862e149e15112a8845151e60d5679f8251a81605179ed8032d629fc63aa97df899e1f34955b8a8b162a275925289152872211d8ae876cef6a1a17efb8592dc56124ffeb8389e75e09d482b81563fd200b77167efc8e69f70bb2e7c818b1dece3e5a8a42099a26118fb88b8b49e1f78f2f86f4984e17ef0d084f4000a0f7708c82b99ea6062100d804a5f15fc02ea67dac149df134b8b7ae4c515e5ce48d89f8fd0a24c9fa4885c40aa1dd4302867be7b615c15aa84525daa0c897a581e0fa52023bed37f2d45f5f6f335d7c3e8badeacded7791c9409ddeb1c389aff07a238264e87ffccba1c2f6ca860326be139192f83aef6f6098bc8d8100e81dfe26f0e7dfe85e9f181ec47ab0e13de3c40be77222899d5164c38966e3ea223acf787a358ca1a8aa92858a6576116164a830ac4be0683759801ad495f9e618a7cbe39a5eba9dd078ffea79dc0136f74ed5cc1cb232cc891dd75a20f33a08746e4da18e5e598511a42e0f313438266693e037624d7f30a54df5808927b6d5241e5685957728a029d36d214727472c1bfd9f2988d4caca1faba4a86ea70e617412218498e2ea0d0103c81c20cc60067c1f7e4470a9f100c477a0df40ddebf352752890a1c9edd306fabd781b2f45f9888bbe3a1e640f3868dfcf6159c5e9842021a20ad0d34811db04dfd5957f7d57c5e5ec7368078a3bf6dd7b799272feaaf9bf69b5a6c8602a1a4197688842b1aa1d1c79c8631890613f79b083a7605a08a0a2d807953d5fa4aedf7c6b17b9e7e2b8b773391e1d0651e170ac8eadb3cc20a68f3b36992d839f87f9a51a1bd4e4585d515161252d78832e9f1206707267fd4f75df73c83f7b7e6989e351edc75c1d061c8e65a96e386509a70e84964e520ed7ea22b987b0988a1a8d4ef8578a12210ae14082b5ddca044041f7f309ae5f42e19e7a91bb59dec122d7450001dc15acc36bae52659948ce7604d6e1966c88ea87678bfa1945b98851c2d320f09507823d1c8202101177e8c3e6df11fafe79a50d29da3057e72de2fddb9ceb5d691d36758ac6b5f5b2b06514a86841871e7f6a17fe24184bfb9420d648cf81c45b39ffdfe107de7e1f9ee1145e78b85efdd59f8cf716c5f9db2429f6668bc4197bffb8d5597e0292936d8986d572da16b68ea846345520bbfc97814b99f1fdafb097d438581eb02dbe77cbb0cdd10ec206ffa8f5daab688f63fa51bd6d34d3f4fd401910304a73868c664a156ef948406d15e0a1b05e80d2d8a9fb7f8027c9f2909e7f471d76df029dcc7df706e88bf19a32a7286168df655e69ef04a0cc010da2b309864359ba142763d83aa5d6e0876426805a1765f94f4fa7bfacc91e4e607d75f2546dc7ed2c16d16eed99b9e5c15ed76d094f9f0a244457e8cb11408f (30 *ₙ i)) 1073741824
def fitsGrid (i : ℕ) :=
 gUn 144500 63000 (gridX i) (gridY i) 0 0 0 +ₙ giF *ₙ gridCap i ≤ₙ gjs
theorem validGrid : (List.range 272).all fitsGrid = true := by decide +kernel

def seeded (b u : ℕ) (v : ℤ) :=
 let i := ((b -ₙ 36) /ₙ 18) *ₙ 16 +ₙ ((u -ₙ 24) /ₙ 8)
 (i ≤ₙ 271) && (gridX i ≤ₙ b) && (gridY i ≤ₙ u) && (v.toNat ≤ₙ gridCap i)

theorem seeded.sound {b u : ℕ} {v : ℤ} (h : seeded b u v = true) :
    (dLX 144500 63000 b u 0 0 0:ℤ) + giF*v ≤ gjs := by
  simp only [seeded,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨hh,hb⟩,hu⟩,hv⟩ := h
  let i := ((b-36)/18)*16+(u-24)/8
  have hi := List.all_eq_true.mp validGrid i (List.mem_range.mpr (Nat.lt_succ_of_le hh))
  simp only [fitsGrid,Nat.ble_eq,gUo] at hi
  have h₁ : 0 < gridX i := Nat.add_pos_left (by decide) _
  have h₂ : 0 < gridY i := Nat.add_pos_left (by decide) _
  have hp : dLX 144500 63000 (gridX i) (gridY i) 0 0 0 +
      giF * gridCap i ≤ gjs := by
    simp only [dLX,gjo,Nat.zero_min]
    exact hi
  have ho : dLX 144500 63000 b u 0 0 0 ≤
      dLX 144500 63000 (gridX i) (gridY i) 0 0 0 := by
    rw [gj4 (h₁.trans_le hb) (h₂.trans_le hu),gj4 h₁ h₂]
    exact gw3 _ _ _ _ _ _ hb hu
  have hh' : v ≤ gridCap i := by change v.toNat ≤ gridCap i at hv;omega
  exact le_trans (add_le_add (Int.ofNat_le.mpr ho) (mul_le_mul_of_nonneg_left hh' (by positivity)))
    (by exact_mod_cast hp)

def swing (F : gxq) (Gr : gxo) (E : giA) :=
 let a := 1 +ₙ (F.s -ₙ Gr.k *ₙ F.gx -ₙ 114 *ₙ F.d)
 let b := 1 +ₙ (F.t -ₙ Gr.k *ₙ F.gy -ₙ 979 *ₙ F.d)
 a *ₙ (E.b1 -ₙ E.b0) +ₙ 1 ≤ₙ b *ₙ (E.u1 -ₙ E.u0)
def square (G : gxq) (Gr : gxo) (V : giA) (A : gjB) (E : giA) :=
  seeded (E.b0+A.r) (E.u0+A.w) (G.gxs Gr V A E) ||
  decide ((gUn 144500 63000 (E.b0+A.r) (E.u0+A.w) 0 0 0:ℤ) +
      giF * G.gxs Gr V A E ≤ gjs)


theorem square.ok (h : square F Gr V A E = true) : F.cell Gr V A E := by
  simp only [square,Bool.or_eq_true,decide_eq_true_eq,gUo] at h
  rcases h with h|h
  · exact seeded.sound h
  simp only [gxq.cell,dLX,gjo,Nat.zero_min]
  exact h
def branch (G : gxq) (Gr : gxo) (V : giA) (A : gjB) : ℕ → giA → Bool
  | 0, E => square G Gr V A E
  | n+1, E =>
     square G Gr V A E ||
      (branch G Gr V A n (E.giS (swing G Gr E) false) &&
       branch G Gr V A n (E.giS (swing G Gr E) true))

def span (G : gxq) (Gr : gxo) (V : giA) (A : gjB) :=
  decide (335 < V.b0+A.r ∨ 145 < V.u0+A.w) || branch G Gr V A 20 (gxq.gxr V A)

variable {G : gxq} {n : ℕ}
theorem branch.sound (h : branch G Gr V A n E = true) (he : E.has B U)
    (hx : 0<E.b0) (hy : 0<E.u0) : G.amB Gr V A B U := by
  induction n generalizing E with
  | zero =>
    exact cell.sound (square.ok h) he hx hy
  | succ n ih =>
    simp only [branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨l,r⟩
    · exact cell.sound (square.ok h) he hx hy
    rcases he.giS (swing G Gr E) with hs|hs
    · exact ih l hs (forward he hx hy).1 (forward he hx hy).2
    exact ih r hs (forward he hx hy).1 (forward he hx hy).2

theorem span.sound (h : span G Gr V A = true) (hg : G.gxu Gr V)
    (he : V.has B U) (hb : B+A.r ≤ 335) (hu : U+A.w ≤ 145) :
    G.amB Gr V A B U := by
  simp only [span,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := he
  rcases h with h|h
  · omega
  apply branch.sound h _ hg.1 hg.2.1
  dsimp only [gxr,giA.has]
  omega

def dLS (Gr : gxo) (L : List gjB) (V : giA) (G : gxq)
    (s q p : gwS) :=
  decide (G.gxu Gr V) && (L.all (span G Gr V)) &&
  run G Gr V (Gr.region V 0) 0 s &&
  run G Gr V (Gr.region V 1) 1 q &&
  run G Gr V (Gr.region V 2) 2 p

universe l
theorem deliver {G : gxq} {s : gwS} {A : gjB} {q p : gwS}
    (hz : Gr.gx5 A) (hg : G.gxu Gr V)
    (h₀ : ∀ B U, V.has B U → B+A.r ≤ 335 → U+A.w ≤ 145 → G.amB Gr V A B U)
    (h₁ : run G Gr V (Gr.region V 0) 0 s = true)
    (h₂ : run G Gr V (Gr.region V 1) 1 q = true)
    (h₃ : run G Gr V (Gr.region V 2) 2 p = true) : gx4.{l} Gr.k A V := by
  intro α I H S b u m B U R W F h hv wide
  obtain ⟨_,_,hw,_⟩ := h.front
  have hr := hz.2.2.2.1.trans hw.small
  have hu := hz.2.2.2.2.trans hw.few
  have hd := h₀ B U hv ((Nat.add_le_add_left hw.small _).trans h.hB) ((Nat.add_le_add_left hw.few _).trans h.hU)
  refine balance hg h hz hv hd ?_ ?_ ?_
  · intro i hi
    have hf := h.selection hz hi
    have ha : Gr.gx6 0 (b i) (u i) B U (m i) := hf
    refine run.sound h₁ ha ?_ hv hg.1 hr hu wide
    have := hf.item.aaS
    have := hf.item.us
    have := hf.width
    have := hf.weight
    have := hv.2.1
    have := hv.2.2.2
    simp only [region,if_true,giA.has]
    omega
  · intro i hi
    obtain ⟨ha,hb,hc,hd,he⟩ := h.high i hi
    have hh : Gr.gx6 2 (b i) (u i) B U (m i) := by
      simp only [gx6,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
      exact ⟨ha,hd,he⟩
    refine run.sound h₃ hh ?_ hv hg.1 hr hu wide
    have := ha.ux
    have := ha.extent.2.2.2
    norm_num [region,giA.has,gwW] at this ⊢
    omega
  · intro i hi
    have ha := h.extra i hi
    have hh : Gr.gx6 1 (b i) (u i) B U (m i) := by
      simp only [gx6,show ¬(1:ℕ)=0 by decide,if_false,if_true]
      exact ha
    exact run.sound h₂ hh ha.1.extent hv hg.1 hr hu wide

end gT7
open gT7
universe l
theorem gxp.gyG {Gr : gxo} {L : List gjB} {V : giA}
    (G : gxq) (s q p : gwS)
    (hg : gT7.dLS Gr L (Gr.gxC V) G s q p = true) : gxp.{l} Gr L V := by
  intro A ha hz α I H S b u m B U R W F h hv
  simp only [gT7.dLS,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hc,hf⟩,hm⟩,hs⟩,hh⟩ := hg
  refine deliver hz hc ?_ hm hs hh h (h.gxC hz hv)
  intro B U hv
  exact gT7.span.sound (hf A ha) hc hv
end aaa.aeP
end
