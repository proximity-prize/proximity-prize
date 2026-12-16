import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section


section NewGrid
variable {F : Type} [Field F] {S : Source F} {a b p : F[X]}
variable [CharP F 2] (η : BF64 →+* F)
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
def Limit48 (y:ℕ) := if y≤2048 then (4100+y)/5 else (500+3*y)/5

private theorem axis256
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤3328)
    (dt : S.U.natDegree=512*S.e.natDegree+256) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 12 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 4 6 0 162 27 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis512
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤3072)
    (dt : S.U.natDegree=512*S.e.natDegree+512) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 11 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 4 4 0 323 22 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis1024
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤2048)
    (dt : S.U.natDegree=512*S.e.natDegree+1024) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 6 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 5 3 0 690 23 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis1536
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤3072)
    (dt : S.U.natDegree=512*S.e.natDegree+1536) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 9 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 5 0 306 17 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis2560
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤3072)
    (dt : S.U.natDegree=512*S.e.natDegree+2560) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 7 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 4 0 196 14 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis3072
    (f:Frame S 512 4096 a b p)
    (lo : 1024< S.U.natDegree) (hi : S.U.natDegree≤3072)
    (dt : S.U.natDegree=512*S.e.natDegree+3072) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 6 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 3 0 132 11 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis1024top
    (f:Frame S 512 4096 a b p)
    (lo : 2048< S.U.natDegree) (hi : S.U.natDegree≤3072)
    (dt : S.U.natDegree=512*S.e.natDegree+1024) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 10 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 3 0 220 11 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · unfold Limit48
    split <;> omega
  · decide

private theorem axis2048d0
    (f:Frame S 512 4096 Hi Lo p)
    (ed : S.e.natDegree=0)
    (dt : S.U.natDegree=512*S.e.natDegree+2048) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 4 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
  by_cases sm : V≤2304
  ·
    apply grid u v w 1 1 1 56 7 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide
  ·
    apply grid u v w 3 1 1 240 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide

private theorem axis2048d1
    (f:Frame S 512 4096 Hi Lo p)
    (ed : S.e.natDegree=1)
    (dt : S.U.natDegree=512*S.e.natDegree+2048) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 6 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
  by_cases sm : V≤2304
  ·
    apply grid u v w 2 1 1 54 9 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide
  ·
    apply grid u v w 3 1 1 192 14 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide

private theorem axis2048d2
    (f:Frame S 512 4096 Hi Lo p)
    (ed : S.e.natDegree=2)
    (dt : S.U.natDegree=512*S.e.natDegree+2048) :
    Cut S (Limit48 S.U.natDegree) := by
  have t:=f.top
  have cc : S.e.natDegree+max S.e.natDegree p.natDegree ≤ 8 := by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
  by_cases sm : V≤2176
  ·
    apply grid u v w 2 1 1 48 8 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide
  ·
    apply grid u v w 3 1 1 96 12 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk : k.val=0 ∨ k.val=1 := by omega
      have hk' : k'.val=0 ∨ k'.val=1 := by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk',zero_mul,one_mul] at eq <;> ext <;> dsimp only <;> omega
    · unfold Limit48
      split <;> omega
    · decide


private theorem limit48 (f:Frame S 512 4096 Hi Lo p)
    (hi : S.U.natDegree<3584) : Cut S (Limit48 S.U.natDegree) := by
  by_cases sm : S.U.natDegree≤1024
  · exact f.direct _ (by unfold Limit48; split <;> omega)
  have := f.top
  have t : S.U.natDegree=512*S.e.natDegree+256 ∨
      S.U.natDegree=512*S.e.natDegree+512 ∨ S.U.natDegree=512*S.e.natDegree+1024 ∨
      S.U.natDegree=512*S.e.natDegree+1536 ∨ S.U.natDegree=512*S.e.natDegree+2048 ∨
      S.U.natDegree=512*S.e.natDegree+2560 ∨ S.U.natDegree=512*S.e.natDegree+3072 := by omega
  rcases t with t|t|t|t|t|t|t
  · exact axis256 f (by omega) (by omega) t
  · exact axis512 f (by omega) (by omega) t
  · by_cases lo : S.U.natDegree≤2048
    · exact axis1024 f (by omega) (by omega) t
    exact axis1024top f (by omega) (by omega) t
  · exact axis1536 f (by omega) (by omega) t
  · have x : S.e.natDegree=0 ∨ S.e.natDegree=1 ∨ S.e.natDegree=2 := by omega
    rcases x with x|x|x
    · exact axis2048d0 η f x t
    · exact axis2048d1 η f x t
    exact axis2048d2 η f x t
  · exact axis2560 f (by omega) (by omega) t
  exact axis3072 f (by omega) (by omega) t

end NewGrid

structure Caps48 (H z y m : ℤ) : Prop extends Caps46 H z y m where
  level128_48 : H=128 → (y≤2048 ∧ 5*m ≤ 4100+y) ∨ (2304≤ y ∧ 5*m≤500+3*y) ∨
    (3584≤ y ∧ 100*m≤43000+59*y) ∨ 4608≤ y

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
private theorem pow_eq48 (j i : ℕ) (h : ((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)) : j=i := by
  have x : (2:ℕ)^j=2^i := by exact_mod_cast h
  exact Nat.pow_right_injective (by decide : 2 > (1:ℕ)) x

theorem caps48 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (jn : J≠0) (en : e≠0)
    (gd : A.secondG B=J^(2^j)) (ed : B.den=e^(2^j))
    (num : 2^j * J.natDegree = 524288+B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    Caps48 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites) := by
  intro U

  have cap := caps46 A B j J e jn en gd ed num sites
  refine ⟨cap,?_⟩
  intro hh
  have h7 : j=7 := pow_eq48 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩ := prepare A B 7 J e jn en gd ed num sites low7 high7 4096
    (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t : S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree) := f.top
  by_cases big : 3584≤ U.natDegree
  · have old := cap.level128_46 hh
    dsimp only [U] at old big ⊢
    omega
  have cut := bound _ (f.witness (limit48 emb f (by omega)))
  unfold Limit48 at cut
  split at cut <;> omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
