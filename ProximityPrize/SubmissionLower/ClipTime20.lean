import ProximityPrize.SubmissionLower.BoxCut17v5x19
/- Local forms of the current PriceRow.check and ClipBundle20.check.
   The order sum uses TicketCost18 as in the earlier Gable pricing proof. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bQN
open Biv adH aab adI bF8
open Biv.dFC
private def gateBox20 (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (w≤a ∧ dF1 a w n ≤ n*aiJ a w-aFQ a w)

private theorem stepBox20 : Flat.vae=Flat.bkk := by
  funext b u a w y l t j δ
  simp only [Flat.vae,Flat.bkk,Flat.vah,Flat.step,Flat.vab,Flat.bhb,
    dF2,Flat.u9o] <;> rfl

def bGG.rateBox20 (b u g y a w l m e r t : ℕ) (F : ℕ → ℕ) (x : bGG) : Bool :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ 0<y ∧ b+g≤a+w-y) &&
  gateBox20 (a-b) (w-u) m &&
  aaq.check (fun i => aaq.check (fun j =>
    let f := x.base + x.slope * F j
    decide (x.aaK*i ≤ f) &&
      Flat.vae b u a w y (b+g) (m-e*(j+t*i)) j (f-x.aaK*i))
    (b+u+1)) (r+1)

theorem rateBox20_eq : bGG.rateBox20=bGG.check := by
  funext b u g y a w l m e r t F x
  simp only [bGG.rateBox20,bGG.check,stepBox20,gateBox20,Flat.biL,dF2]

def cf4.checked20 (b u L₀ L₁ n₀ n₁ r c : ℕ) (F : ℕ → ℕ) (z : Rule) (v : cf4) : Bool :=
  (v.aav.rateBox20 b u v.g v.cut v.a v.w v.l v.m v.e r v.t F &&
    adH.ready v.a v.w v.w v.w (v.a+v.w-v.cut) &&
    adH.ready (v.a-b) (v.w-u) (v.w-u) (v.w-u) (v.a+v.w-v.cut-(b+v.g)) &&
    decide (v.cut+v.g≤v.w)) &&
  decide (0<z.den ∧ (L₀=131962*b ∨ 132167*b≤L₀) ∧ 132167*b≤L₁ ∧
    v.e*(L₁+v.t*n₁+178276-131962)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178276) &&
  v.cfi b u L₀ 891 n₀ c z && v.cfi b u L₁ 891 n₀ c z &&
  v.cfi b u (max L₀ (132167*b)) 1096 n₀ c z && v.cfi b u L₁ 1096 n₀ c z &&
  v.cfi b u L₀ 891 n₁ c z && v.cfi b u L₁ 891 n₁ c z &&
  v.cfi b u (max L₀ (132167*b)) 1096 n₁ c z && v.cfi b u L₁ 1096 n₁ c z

theorem checked20_eq : cf4.checked20 = cf4.check := by
  funext b u i j m n r c F z v
  simp only [cf4.checked20,cf4.check,rateBox20_eq]

variable {six : Bool} {d b u gc N r i j k m n p m₀ c : ℕ} {z z' : Rule} {row : ai8}

/-- Expose exactly the fields used by the angle, independently of the cut. -/
def tiltFields20 (d5i : Bool) (o : aiH) (a w l e d b u p : ℕ) (row : ai8) : Bool :=
  if d=0 then jXA d5i o row b u a w l e p
  else if d=3 then jXD o row b u a w l e p
  else o.dcB row b u a w l e p 0

abbrev tilt20 (_ : dcG six d b u N m₀ p row) (pack : cf2) : Bool :=
  tiltFields20 pack.d5i pack.o pack.v.a pack.v.w pack.v.l pack.v.e d b u p row

theorem bid20 (h : dcG six d b u N m₀ p row) (pack : cf2)
    (ha : tilt20 h pack=true)
    (ht : pack.v.checked20 b u i j m n r pack.o.cap id z=true) :
    bQM six d b u pack.v.g N r i j m n z := by
  rw [checked20_eq] at ht
  apply bQO h pack
  rw [cf2.check,Bool.and_eq_true]
  exact ⟨ha,ht⟩

/- At the second endpoint only the denominator and eight corner tests depend on the rule. -/
def cf4.margin20 (b u i j m n c : ℕ) (z : Rule) (v : cf4) : Bool :=
  decide (0<z.den) &&
  v.cfi b u i 891 m c z && v.cfi b u j 891 m c z &&
  v.cfi b u (max i (132167*b)) 1096 m c z && v.cfi b u j 1096 m c z &&
  v.cfi b u i 891 n c z && v.cfi b u j 891 n c z &&
  v.cfi b u (max i (132167*b)) 1096 n c z && v.cfi b u j 1096 n c z

theorem margin20_iff {v : cf4} {F : ℕ → ℕ}
    (h : v.check b u i j m n r c F z=true) :
    v.margin20 b u i j m n c z'=true ↔ v.check b u i j m n r c F z'=true := by
  simp only [cf4.check,cf4.margin20,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,_,hh⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  simp only [ht,hh,true_and,and_true]
end aaa.aap.bQN
end
