import ProximityPrize.SubmissionBinaryLower.JetBridge42
import ProximityPrize.SubmissionBinaryLower.AlphaTable39
import ProximityPrize.SubmissionBinaryLower.AlphaWallCostMain6437
import ProximityPrize.SubmissionBinaryLower.AlphaWallCostNear6437
import ProximityPrize.SubmissionBinaryLower.Parity6438
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

structure Spec where
  low : ℤ
  penalty : ℤ
  zero : ℤ
  minus : ℤ
  one : ℤ
  near1 : ℤ
  near2 : ℤ
  near4 : ℤ
  main0 : ℤ
  main1 : ℤ
  main2 : ℤ
  main3 : ℤ
  main4 : ℤ
  main5 : ℤ
  main6 : ℤ
  main7 : ℤ
  rest : ℤ
  skip : Bool
  near3 : ℤ
  multi : ℤ

def eSpec : Spec := ⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
def dSpec : Spec := ⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
def psiSpec : Spec := ⟨-6,1,0,-2,-3,-4,0,6,-6,-6,-6,-4,-2,0,-3,-6,-2,false,0,2⟩
def auxSpec : Spec := ⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,3,2⟩
def skipSpec : Spec := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,true,0,0⟩

structure Info (d : Spec) (m b ν y z : ℤ) : Prop where
  floor : d.low + d.penalty * min 0 b ≤ y
  mult : 2≤m → 0≤b → d.rest ≤ y
  plain : m=0 → b=0 → 0≤y
  pole : m=0 → 0<z → d.zero + d.penalty*min 0 b ≤ y
  left : m=0 → b= -1 → d.minus ≤ y
  right : m=0 → b=1 → d.one ≤ y
  n1 : m=1 → b=0 → 1≤ν → d.near1≤y
  n2 : m=1 → b=0 → 2≤ν → d.near2≤y
  n4 : m=1 → b=0 → 4≤ν → d.near4≤y
  m0 : m=1 → b=0 → d.main0≤y
  m1 : m=1 → b=1 → d.main1≤y
  m2 : m=1 → b=2 → d.main2≤y
  m3 : m=1 → b=3 → d.main3≤y
  m4 : m=1 → b=4 → d.main4≤y
  m5 : m=1 → b=5 → d.main5≤y
  m6 : m=1 → b=6 → d.main6≤y ∧ d.skip=false
  m7 : m=1 → 7≤b → d.main7≤y
  pos : d.penalty=0 ∨ d.penalty=1
  mn : 2≤m → b=0 → 0<ν → d.rest+d.multi*ν≤y
  n3 : m=1 → b=0 → 3≤ν → d.near3≤y

variable {m b ν y z l : ℤ}

theorem eInfo (h : FifthJet.Local .e m b ν l y) (p : 0<z → 0≤y) : Info eSpec m b ν y z := by
  refine ⟨?_,fun a _ => h.2.1 a,h.2.2.1,?_,fun _ _ => h.1,?_,fun _ _ _ => h.1,
    fun a => (h.2.2.2.2 a).2.2.2.1,fun a => (h.2.2.2.2 a).2.2.2.2,fun _ _ => h.1,
    ?_,?_,?_,fun _ _ => h.1,?_,?_,fun _ _ => h.1,Or.inl rfl,fun a _ _ => by simpa [eSpec] using h.2.1 a,
    fun a x n => (h.2.2.2.2 a).2.2.2.1 x (by omega)⟩
  · simpa [eSpec] using h.1
  · intro _ q; simpa [eSpec] using p q
  · intro a h1; exact h.2.2.2.1 a h1.ge (by omega)
  · intro a h1; exact (h.2.2.2.2 a).1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).2.1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).2.2.1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).1 (by omega)
  · intro a h1; exact ⟨(h.2.2.2.2 a).2.1 (by omega),rfl⟩

theorem dInfo (h : FifthJet.Local .d m b ν l y) (p : 0<z → 0≤y) : Info dSpec m b ν y z := by
  have b0 (a : m=1) (c : b=0) := (h.2.2 a).1 (by omega)
  refine ⟨?_,fun _ _ => h.1,h.2.1,?_,fun _ _ => h.1,fun _ _ => h.1,
    fun a x _ => b0 a x,fun a x _ => b0 a x,fun a x _ => b0 a x,b0,
    ?_,fun _ _ => h.1,?_,?_,?_,fun _ _ => ⟨h.1,rfl⟩,fun _ _ => h.1,Or.inl rfl,fun _ _ _ => by simpa [dSpec] using h.1,
    fun a x _ => b0 a x⟩
  · simpa [dSpec] using h.1
  · intro _ q; simpa [dSpec] using p q
  · intro a h1; exact (h.2.2 a).2.1 (by omega)
  · intro a h1; exact (h.2.2 a).2.2 (by omega)
  · intro a h1; exact (h.2.2 a).1 (by omega)
  · intro a h1; exact (h.2.2 a).2.1 (by omega)

theorem psiInfo (h42 : FifthJet.Trial.Higher42 .psi m b ν y) (pole : m=0 → 0<z → min 0 b≤y) : Info psiSpec m b ν y z := by
  have h := h42.1
  have lo (x : 0≤b) : -6≤y := by have v:=h.1; omega
  refine ⟨?_,?_,fun a => (h.2.2.1 a).1,?_,fun a => (h.2.2.1 a).2.1,fun a => (h.2.2.1 a).2.2,
    fun a x => ((h.2.2.2 a).2.2.2.2 x).1,fun a x => ((h.2.2.2 a).2.2.2.2 x).2.1,
    fun a x => ((h.2.2.2 a).2.2.2.2 x).2.2,fun _ x => lo x.ge,fun _ x => lo (by omega),
    fun _ x => lo (by omega),fun a => (h.2.2.2 a).1,fun a => (h.2.2.2 a).2.1,
    fun a => (h.2.2.2 a).2.2.1,fun a x => ⟨(h.2.2.2 a).2.2.2.1 x,rfl⟩,
    fun _ x => lo (by omega),Or.inr rfl,
    fun a _ n => by have := h42.2 a n; simp only [psiSpec]; omega,
    fun a x n => ((h.2.2.2 a).2.2.2.2 x).2.1 (by omega)⟩
  · simp [psiSpec]; have := h.1; omega
  · intro a x; have := h.2.1 a; change -2≤y; omega
  · intro hm hz; simpa [psiSpec] using pole hm hz

theorem auxInfo (h : FifthJet.Trial.Higher42 .aux m b ν y) : Info auxSpec m b ν y z := by
  obtain ⟨a,c,rfl,hr,mr,hq⟩ := h
  simp only [FifthJet.Trial.Local,FifthJet.Trial.Second42] at hr hq
  constructor <;> try simp [auxSpec]
  all_goals grind
theorem skipInfo (h : FifthJet.Trial.Higher42 .skip m b ν y) : Info skipSpec m b ν y z := by
  simp only [FifthJet.Trial.Higher42,FifthJet.Trial.Local] at h
  constructor <;> simp [skipSpec,h.1] <;> exact h.2

variable {H G L h K r w a i : ℤ} {d : Spec}

def Zero (d : Spec) (H t z L X Y : ℤ) : Prop :=
  (t=0 ∧ 0≤L ∧ 0≤X ∧ 0≤Y) ∨ (t=0 ∧ 0≤L ∧ 0≤X ∧ H≤z ∧ d.zero*H≤Y) ∨
  (4*t=H ∧ d.one*H≤Y) ∨ (4*t=H ∧ H≤z ∧ d.zero*H≤Y) ∨ (2*H≤4*t ∧ d.low*H≤Y) ∨
  (4*t= -H ∧ -H≤X ∧ d.minus*H≤Y) ∨ (4*t= -H ∧ H≤z ∧ d.zero*H≤Y) ∨
  (4*t≤ -2*H ∧ d.low*H+d.penalty*(4*t)≤Y)

theorem zeroCost (t : ℤ) (hH : 16≤H) (hz : 0≤z) (hd : H∣z) (hb : H*b=4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L) (hh4 : 4∣b → 0≤h) (hp : b= -1 → -1≤h)
    (p : Info d (0/H) b 0 y z) : Zero d H t z L (H*h) (H*y) := by
  rw [Int.zero_ediv] at p
  obtain ⟨s,hs⟩ := hd
  let u := b-4*s
  have hn : 0≤s := by by_contra! h; nlinarith only [h,hH,hs,hz]
  have hu : 4*t=H*u := by unfold u; linarith only [hs,hb]
  have hz' : z=0 ∨ H≤z := by
    by_cases h : z=0
    · exact .inl h
    · exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
  have hz0 : z=0 → s=0 := fun h => (mul_eq_zero.mp (by omega : H*s=0)).resolve_left (by omega)
  have hz1 : H≤z → 1≤s := fun h => by have : s≠0 := by intro e; rw [e,mul_zero] at hs; omega
                                      omega
  have m0 (eq : 0≤b) : d.low*H≤H*y := by
    have := p.floor
    rw [min_eq_left eq,mul_zero,add_zero] at this
    nlinarith only [this,hH]
  have m1 (hh : H≤z) (eq : 0≤b) : d.zero*H≤H*y := by
    have := p.pole rfl (by omega)
    rw [min_eq_left eq,mul_zero,add_zero] at this
    nlinarith only [this,hH]
  have types : u≤ -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ 2≤u := by omega
  unfold Zero
  rcases types with hu'|hu'|hu'|hu'|hu'
  · have l : d.low + d.penalty*u ≤ y := by
      have := p.floor
      rcases p.pos with h|h <;> rw [h] at this ⊢ <;> unfold u at * <;> omega
    have q : d.low*H+d.penalty*(4*t) ≤ H*y := by rw [hu]; nlinarith only [l,hH]
    have : 4*t≤ -2*H := by nlinarith only [hu,hu',hH]
    omega
  · rw [hu',mul_neg_one] at hu
    rcases hz' with h0|h1
    · have he : b= -1 := by have := hz0 h0; unfold u at hu'; omega
      have : -H≤H*h := by nlinarith only [hp he,hH]
      have : d.minus*H≤H*y := by nlinarith only [p.left rfl he,hH]
      omega
    have := m1 h1 (by have := hz1 h1; unfold u at hu'; omega)
    omega
  · rw [hu',mul_zero] at hu
    have d4 : 4∣b := ⟨s,by unfold u at hu'; omega⟩
    have l := hL0 (by omega)
    have x : 0≤H*h := mul_nonneg (by omega) (hh4 d4)
    rcases hz' with h0|h1
    · have he : b=0 := by have := hz0 h0; unfold u at hu'; omega
      have : 0≤H*y := mul_nonneg (by omega) (p.plain rfl he)
      omega
    have := m1 h1 (by unfold u at hu'; omega)
    omega
  · rw [hu',mul_one] at hu
    rcases hz' with h0|h1
    · have he : b=1 := by have := hz0 h0; unfold u at hu'; omega
      have : d.one*H≤H*y := by nlinarith only [p.right rfl he,hH]
      omega
    have := m1 h1 (by unfold u at hu'; omega)
    omega
  · have := m0 (by unfold u at hu'; omega)
    have : 2*H≤4*t := by nlinarith only [hu,hu',hH]
    omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
