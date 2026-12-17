import ProximityPrize.SubmissionBinaryLower.JGrid52
import ProximityPrize.SubmissionBinaryLower.JSquare52

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec8:List BF64:=[elt 8579163616932992086,elt 14201539980197455030,elt 380895073862046077,elt 15005724791827166294]
private theorem hi8 : readVec η 6 vec8 (linear η high8)=1:=by
  rw [read_linear,show dot 6 vec8 high8=1 by decide +kernel,map_one]
private theorem lo8_0 : readVec η 6 vec8 ((linear η low8)^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 6 vec8 (shift 0 low8)=0 by decide +kernel,map_zero]
private theorem lo8_1 : readVec η 6 vec8 ((linear η low8)^(2^1))=0:=by
  rw [linear_shift,read_linear,show dot 6 vec8 (shift 1 low8)=0 by decide +kernel,map_zero]

private def vec9:List BF64:=[elt 12896990603122257228,elt 9652093818385525639]
private theorem hi9 : readVec η 6 vec9 (linear η high9)=1:=by
  rw [read_linear,show dot 6 vec9 high9=1 by decide +kernel,map_one]
private theorem lo9_0 : readVec η 6 vec9 ((linear η low9)^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 6 vec9 (shift 0 low9)=0 by decide +kernel,map_zero]

private theorem axis8_1024 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=1024*S.e.natDegree+1024):
    ∃ V:ℕ,64≤ V∧V≤512∧Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
  have hd:(linear η high8).natDegree≤2048:=linear_degree_le η high8 11 (by decide)
  have st2:=f.start (sparse_linear η high8) hd (hi8 η) 2
  have st1:=f.reduce (sparse_linear η low8) dt 1 (by decide)
    (lo8_1 η) 1024 st2 (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  have st0:=f.reduce (sparse_linear η low8) dt 0 (by decide)
    (lo8_0 η) 512 st1 (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,u,a⟩

private theorem axis8_2048 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=1024*S.e.natDegree+2048):
    ∃ V:ℕ,64≤ V∧V≤1024∧Axis S 1 (1*1024) c (d+1*(1024*d)) V:=by
  have hd:(linear η high8).natDegree≤2048:=linear_degree_le η high8 11 (by decide)
  have st1:=f.start (sparse_linear η high8) hd (hi8 η) 1
  have st0:=f.reduce (sparse_linear η low8) dt 0 (by decide)
    (lo8_0 η) 1024 st1 (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,u,a⟩

private theorem axis9_1024 (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
    {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=2048*S.e.natDegree+1024):
    ∃ V:ℕ,64≤ V∧V≤512∧Axis S 1 (1*2048) c (d+1*(2048*d)) V:=by
  have hd:(linear η high9).natDegree≤1024:=linear_degree_le η high9 10 (by decide)
  have st1:=f.start (sparse_linear η high9) hd (hi9 η) 1
  have st0:=f.reduce (sparse_linear η low9) dt 0 (by decide)
    (lo9_0 η) 512 st1 (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,u,a⟩

private theorem price1536 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    (dy:S.U.natDegree=1536):Cut S 460:=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤2:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=extra8_512 η f rfl cc (by omega) dt
  apply grid u v w 8 3 1 63 56 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hk:k.val=0∨k.val=1:=by omega
    have hk':k'.val=0∨k'.val=1:=by omega
    rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
      simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem price2048 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    (dy:S.U.natDegree=2048):Cut S 640:=by
  have t:=f.top
  by_cases ed:S.e.natDegree=0
  · obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f ed (by omega)
    exact ⟨r,hr,q,hq,by omega,uq⟩
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤3:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=axis8_1024 η f rfl cc (by omega) dt
  by_cases small:V≤319
  · apply grid u v w 5 1 2 63 27 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1∨k.val=2:=by omega
      have hk':k'.val=0∨k'.val=1∨k'.val=2:=by omega
      rcases hk with hk|hk|hk <;> rcases hk' with hk'|hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  apply grid u v w 11 1 1 319 43 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hk:k.val=0∨k.val=1:=by omega
    have hk':k'.val=0∨k'.val=1:=by omega
    rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
      simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

omit [CharP F 2] in
private theorem price2560 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    (dy:S.U.natDegree=2560):Cut S 810:=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 5 3 0 511 23 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem price3072 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
    (dy:S.U.natDegree=3072):Cut S 1250:=by
  have t:=f.top
  by_cases z:S.e.natDegree=0
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤3:=by omega
    have dt:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt cc
    apply grid u v (flat S) 2 6 0 1023 20 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases one:S.e.natDegree=1
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
    have dt:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt cc
    obtain ⟨V,lV,uV,w⟩:=axis8_2048 η f rfl cc (by omega) dt
    apply grid u (flat S) w 2 0 1 63 5 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1:=by omega
      have hk':k'.val=0∨k'.val=1:=by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤5:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 8 1 0 1023 17 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide

private theorem price3072high (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
    (dy:S.U.natDegree=3072):Cut S 635:=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤2:=by omega
  have dt:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=axis9_1024 η f rfl cc (by omega) dt
  by_cases small:V≤319
  · apply grid u (flat S) w 12 0 2 63 27 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1∨k.val=2:=by omega
      have hk':k'.val=0∨k'.val=1∨k'.val=2:=by omega
      rcases hk with hk|hk|hk <;> rcases hk' with hk'|hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  apply grid u (flat S) w 15 0 1 319 29 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hk:k.val=0∨k.val=1:=by omega
    have hk':k'.val=0∨k'.val=1:=by omega
    rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
      simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

end

structure Caps52 (H z y m:ℤ):Prop extends Caps46 H z y m where
  level32_52:H=32→15808≤y→16768≤y∨16000+4*z≤y∨m≤11800
  level128_52:H=128→(y≤4352→2*m≤680+y)∧(4608≤y→5376≤y∨2*m≤520+y)
  level64_52:H=64→(y≤8576→3*m≤8448+y→6*m+z≤3*y+11880)∧(548864+16*z≤67*y→9216≤y∨3*m≤8900+y)
  level256_52:H=256→(y=1536→m≤460)∧(y=2048→m≤640)∧(y=2560→m≤810)∧
    (3072≤y→3584≤y∨m≤1250)
  level512_52:H=512→3072≤y→4096≤y∨m≤635

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq52 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
  have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
  exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x

theorem caps52 (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
    (num:2^j*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    Caps52 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites):=by
  intro U
  refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_,?_,?_⟩
  · intro hh lo
    have hp:j=5:=pow_eq52 _ 5 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
      (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=32*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
    by_cases hi:16768≤(U.natDegree:ℤ)
    · exact .inl hi
    right
    by_cases gap:16000+4*(B.den.natDegree:ℤ)≤U.natDegree
    · exact .inl gap
    exact .inr (bound _ (f.witness (Narrow52.price32 emb f (by omega) (by omega) (by omega))))
  · intro hh
    have hp:j=7:=pow_eq52 _ 7 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
      (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=128*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
    constructor
    · intro low
      have x:=bound _ (f.witness (price128 emb f ((S.U.natDegree+680)/2) (.inl (by omega))))
      omega
    intro lo
    by_cases high:5376≤(U.natDegree:ℤ)
    · exact .inl high
    right
    have x:=bound _ (f.witness (price128 emb f ((S.U.natDegree+520)/2) (.inr (by omega))))
    omega
  · intro hh
    have hp:j=6:=pow_eq52 _ 6 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
      (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=64*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
    constructor
    · intro lo old
      by_cases top:S.U.natDegree≤6528
      · have x:=bound _ (f.witness (price64mid emb f top))
        omega
      have yb:6656≤S.U.natDegree:=by omega
      omega
    intro lo
    by_cases high:9216≤(U.natDegree:ℤ)
    · exact .inl high
    right
    have x:=bound _ (f.witness (price64big emb f (by omega) (by omega)))
    omega
  · intro hh
    have hp:j=8:=pow_eq52 _ 8 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
      (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=256*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      exact bound _ (f.witness (price1536 emb f (by omega)))
    · intro h
      exact bound _ (f.witness (price2048 emb f (by omega)))
    · intro h
      exact bound _ (f.witness (price2560 emb f (by omega)))
    intro lower
    by_cases upper:3584≤(U.natDegree:ℤ)
    · exact .inl upper
    exact .inr (bound _ (f.witness (price3072 emb f (by omega))))
  · intro hh lower
    have hp:j=9:=pow_eq52 _ 9 hh
    subst j
    obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
      (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
    change S.U.natDegree=U.natDegree at dy
    change B.den.natDegree=512*S.e.natDegree at dz
    change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
    have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
    by_cases upper:4096≤(U.natDegree:ℤ)
    · exact .inl upper
    exact .inr (bound _ (f.witness (price3072high emb f (by omega))))

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
