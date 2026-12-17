import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Link09Rank24Base

/-! A cumulative simplex embeds two-to-one in each forbidden tail stripe.
    The extra bit records parity of the doubled third count. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Koala6979.Tail99
noncomputable section
open Finset Part27
open Koala6978.Jet4.Row4Bank24000 (cap24000 cap24000_antitone)
open scoped Classical

def legal (a:ℕ) (q:Quad):Prop:=
  q.2.2.1 + q.2.1 + q.1 ≤ cap24000 (a+q.2.2.2+q.2.2.1+q.2.1+q.1)

def kept (a y z:ℕ):= (rectangle (32160-a) y z).filter (legal a)

def origin (k:ℕ):ℕ:=28800+210*k
def border (k:ℕ):ℕ:=cap24000 (origin k)
def side (y k:ℕ):ℕ:=y-border k

abbrev Test:=Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ

def test (y:ℕ):Finset Test :=
  (range 16).sigma fun k => (range 210).sigma fun _h =>
    (range (side y k)).sigma fun u =>
      (range (u+1)).sigma fun v => range (v+1)

def cells (n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def gone (y:ℕ):ℕ:=
  105*(cells (side y 0)+cells (side y 1)+cells (side y 2)+cells (side y 3)+cells (side y 4)+cells (side y 5)+cells (side y 6)+cells (side y 7)+cells (side y 8)+cells (side y 9)+cells (side y 10)+cells (side y 11)+cells (side y 12)+cells (side y 13)+cells (side y 14)+cells (side y 15))

private theorem total (n:ℕ) :
    6*(∑u ∈ range n, ∑v ∈ range (u+1), (v+1))=n*(n+1)*(n+2):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have h: 2 * ∑v∈range (n+1), v = (n+1)*n:=by
      clear ih
      induction n with
      | zero=>simp
      | succ k h =>
        rw [sum_range_succ,mul_add,h];ring
    linear_combination 3*h

theorem test_card (y:ℕ) : (test y).card=2*gone y:=by
  have he (n:ℕ) : (∑u ∈ range n, ∑v ∈ range (u+1), (v+1))=cells n:=by
    rw [cells,← total]
    omega
  simp only [test,card_sigma,card_range,he,sum_const,smul_eq_mul]
  rw [show 16=15+1 by decide,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  unfold gone
  ring

def encode (a:ℕ) (x:Test):Quad × ℕ :=
  let k := x.1
  let h := x.2.1
  let u := x.2.2.1
  let v := x.2.2.2.1
  let w := x.2.2.2.2
  let d := w/2
  let c := v-w
  let r := border k+1+(u-v)
  (⟨d,c,r-c-d,origin k+h-a-r⟩,w%2)
private theorem border_min {k:ℕ} (hk:k<16) : 8000 ≤ border k:=by
  interval_cases k <;> decide +kernel

private theorem slot {a y:ℕ} (ha:a+y≤28800) (hy:y≤13920)
    {k h u v w:ℕ} (mem:(⟨k,h,u,v,w⟩:Test)∈test y) :
    let r:=border k+1+(u-v)
    let e:=encode a ⟨k,h,u,v,w⟩
    a + e.1.2.2.2 + e.1.2.2.1 + e.1.2.1 + e.1.1 = origin k+h ∧
    e.1.2.2.1 + e.1.2.1 + e.1.1 = r:=by
  simp only [test,mem_sigma,mem_range,side] at mem
  have:=border_min mem.1
  simp only [encode,origin]
  omega

private theorem inside {a y z:ℕ} (ha:a+y≤28800) (hy:y≤13920) (hz:y≤2*z+8000)
    {x:Test} (mem:x∈test y) :
    encode a x ∈ ((rectangle (32160-a) y z).filter (fun q=>¬legal a q)) ×ˢ range 2:=by
  rcases x with ⟨k,h,u,v,w⟩
  have eq:=slot ha hy mem
  simp only [test,mem_sigma,mem_range,side] at mem
  have lo:=border_min mem.1
  have cap:=cap24000_antitone (Nat.le_add_right (origin k) h)
  change cap24000 _ ≤ border k at cap
  rw [mem_product,mem_filter,mem_range]
  simp only [legal,encode,rectangle_mem] at eq ⊢
  rw [eq.1]
  unfold origin at eq cap ⊢
  omega

private theorem inj {a y:ℕ} (ha:a+y≤28800) (hy:y≤13920) :
    Set.InjOn (encode a) (test y):=by
  rintro ⟨k,h,u,v,w⟩ h₁ ⟨l,g,p,q,r⟩ h₂ e
  have s₁:=slot ha hy h₁
  have s₂:=slot ha hy h₂
  rw [e] at s₁
  simp only [Finset.mem_coe,test,mem_sigma,mem_range,side] at h₁ h₂
  unfold origin at s₁ s₂
  have hboth:=s₁.1.symm.trans s₂.1
  have heq:=s₁.2.symm.trans s₂.2
  obtain ⟨_,hh,_,hv,hw⟩:=h₁
  obtain ⟨_,hg,_,hq,hr⟩:=h₂
  clear s₁ s₂
  have kl:k=l:=by omega
  subst l
  have hg:h=g:=by omega
  subst g
  have he:=congrArg Prod.snd e
  have hd:=congrArg (fun x:Quad × ℕ => x.1.1) e
  have hc:=congrArg (fun x:Quad × ℕ => x.1.2.1) e
  simp only [encode] at he hd hc
  have wr:w=r:=by omega
  subst r
  have vq:v=q:=by omega
  subst q
  have up:u=p:=by omega
  subst p
  rfl

theorem kept_card (a y z:ℕ) (ha:a+y≤28800) (hy:y≤13920) (hz:y≤2*z+8000) :
    (kept a y z).card ≤ Proof07.Prefix.rectFast (32160-a) y z - gone y:=by
  have h:=card_le_card_of_injOn (encode a) (s:=test y) (t:=
    ((rectangle (32160-a) y z).filter (fun q=>¬legal a q)) ×ˢ range 2)
    (fun _ hx => inside ha hy hz hx) (inj ha hy)
  rw [test_card,card_product,card_range] at h
  have :=card_filter_add_card_filter_not (s:=rectangle (32160-a) y z) (legal a)
  rw [← Proof07.Prefix.rect_eq]
  unfold kept
  omega

end
end Koala6979.Tail99

