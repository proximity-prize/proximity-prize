import ProximityPrize.SubmissionBinaryLower.JMass48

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
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]}

def Offset52 (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64 →+* F)
    (w:List BF64) (v:ℕ):Prop:=
  ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q ∧
    Pattern P (denom S r) (denom S r*h+q) g∧readVec η 5 w g=1 ∧
    (denom S r*h+q).natDegree≤(denom S r).natDegree+v

variable {η:BF64 →+* F} {w:List BF64}

theorem Frame.start52 (f:Frame S P D h l p) (sh:Sparse h)
    (hd:h.natDegree≤D) (id:readVec η 5 w h=1) (r:ℕ):Offset52 S P r h η w D:=by
  have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
  refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
  rw [add_zero]
  exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)

theorem Frame.reduce52 (f:Frame S P D h l p) (sl:Sparse l) {T v:ℕ}
    (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i≤ r)
    (drop:readVec η 5 w (l^(2^i))=0)
    (u:ℕ) (off:Offset52 S P r h η w v) (eq:v=2^i*T) (pos:0< v)
    (gap: ∀ m:ℕ,u < m→m < v → ¬P∣m ∧ ¬∃ j,m=2^j):
    Offset52 S P r h η w u:=by
  obtain ⟨q,g,z,pt,rd,d⟩:=off
  obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw [eq,f.jet_deg dt le]) pos gap
  let Q:=jet S r (2^i)
  refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
  · rw [←add_assoc]
    exact pt.add ((f.jet_pattern sl i r le).scale a)
  · rw [read_add,rd,read_scale,drop,mul_zero,add_zero]
  rw [←add_assoc]
  exact da

end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
theorem Frame.finish52 (f:Frame S P D h l p) {d c v:ℕ}
    (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<32)
    (len:2^(5+w.length)≤ P) (off:Offset52 S P r h η w v):
    ∃ T:ℕ,32≤ T∧T≤ v∧Offset52 S P r h η w T∧Axis S 1 (r*P) c (d+r*(P*d)) T:=by
  obtain ⟨q,g,z,pt,rd,dg⟩:=off
  let E:=denom S r
  let H:=E*h+q
  have en:E≠0:=denom_ne S r f.en
  have de:E.natDegree=r*(P*d):=by unfold E;rw [denom_deg,f.len,ed]
  have low:E.natDegree+32≤ H.natDegree:=by
    by_contra! sm
    have eq:readVec η 5 w g=readVec η 5 w 0:=by
      apply read_agree
      intro i lo hi
      have m:(2:ℕ)^i < P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
      have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
      have ll:32≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
      have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
      have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top
      rw [coeff_zero]
      exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
    rw [rd,read_zero] at eq
    exact one_ne_zero eq
  let T:=H.natDegree-E.natDegree
  have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
  have tlo:32≤ T:=by omega
  have thi:T≤ v:=by change H.natDegree≤ E.natDegree+v at dg;omega
  have hn:H≠0:=by intro z;rw [z,natDegree_zero] at low;omega
  obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
  have base:Packed S 1 (r*P) c (S.e*E):=by
    simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
  have both:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
    simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
  have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
    have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw [f.ej];ring
    have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
      rw [natDegree_mul f.en hn,hd,ed,de,add_assoc]
    have lt:(p*E).natDegree < (S.e*H).natDegree:=
      natDegree_mul_le.trans_lt (by rw [dl,de];omega)
    rw [id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
  have nz:S.J*E+S.e*q≠0:=by intro ht;rw [ht,natDegree_zero] at top;omega
  exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,⟨_,mul_ne_zero f.en en,by rw [natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩

theorem Offset52.skip {u v:ℕ} (a:Offset52 S P r h η w u) (k:ℕ) (lt:u < v)
    (gap: ∀ i:ℕ,k < i→i < v → ¬P∣i ∧ ¬∃ j,i=2^j):
    Offset52 S P r h η w k:=by
  obtain ⟨q,g,z,pt,rd,dg⟩:=a
  exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) gap⟩

end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec6:List BF64:=[elt 9189679522729037190,elt 9095027375779743277,elt 3835939462963569642]
private theorem hi6 : readVec η 5 vec6 (linear η high6)=1:=by
  rw [read_linear,show dot 5 vec6 high6=1 by decide +kernel,map_one]
private theorem lo6_0 : readVec η 5 vec6 ((linear η low6)^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 5 vec6 (shift 0 low6)=0 by decide +kernel,map_zero]
private theorem lo6_1 : readVec η 5 vec6 ((linear η low6)^(2^1))=0:=by
  rw [linear_shift,read_linear,show dot 5 vec6 (shift 1 low6)=0 by decide +kernel,map_zero]

private def bigVec6:List BF64:=[elt 1337159863974963634,elt 16724387586854035051]
private theorem bigHi6 : readVec η 6 bigVec6 (linear η high6)=1:=by
  rw [read_linear,show dot 6 bigVec6 high6=1 by decide +kernel,map_one]
private theorem bigLo6_0 : readVec η 6 bigVec6 ((linear η low6)^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 6 bigVec6 (shift 0 low6)=0 by decide +kernel,map_zero]

private def vec7:List BF64:=[elt 1023422884874218265,elt 9407229660284169416,elt 7806951999081927768,elt 2382128017496103213]
private theorem hi7 : readVec η 5 vec7 (linear η high7)=1:=by
  rw [read_linear,show dot 5 vec7 high7=1 by decide +kernel,map_one]
private theorem lo7_0 : readVec η 5 vec7 ((linear η low7)^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 5 vec7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem lo7_1 : readVec η 5 vec7 ((linear η low7)^(2^1))=0:=by
  rw [linear_shift,read_linear,show dot 5 vec7 (shift 1 low7)=0 by decide +kernel,map_zero]
private theorem lo7_2 : readVec η 5 vec7 ((linear η low7)^(2^2))=0:=by
  rw [linear_shift,read_linear,show dot 5 vec7 (shift 2 low7)=0 by decide +kernel,map_zero]

private theorem step6 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
    {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<32)
    (dt:S.U.natDegree=256*S.e.natDegree+4096):
    ∃ V:ℕ,32≤ V∧(V≤3840∨4352≤V∧V≤7936)∧Axis S 1 (2*256) c (d+2*(256*d)) V:=by
  have hd:(linear η high6).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
  have st:=f.start52 (sparse_linear η high6) hd (hi6 η) 2
  have st1:=f.reduce52 (sparse_linear η low6) dt 1 (by decide)
    (lo6_1 η) 7936 st (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
  by_cases sm:Offset52 S 256 2 (linear η high6) η vec6 4096
  · have st0:=f.reduce52 (sparse_linear η low6) dt 0 (by decide)
      (lo6_0 η) 3840 sm (by decide) (by decide) (by
        intro m lo hi
        exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
    obtain ⟨V,l,u,_,a⟩:=f.finish52 ed cc pd (by decide) st0
    exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.finish52 ed cc pd (by decide) st1
  refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
  by_contra! hV
  exact sm (off.skip 4096 hV (by
    intro m lo hi
    exact ⟨by omega,power_gap 12 m lo (by omega)⟩))

private theorem step6big (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
    {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=256*S.e.natDegree+8192):
    ∃ V:ℕ,64≤ V∧V≤7936∧Axis S 1 256 c (d+256*d) V:=by
  have hd:(linear η high6).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
  have st:=f.start (sparse_linear η high6) hd (bigHi6 η) 1
  have st0:=f.reduce (sparse_linear η low6) dt 0 (by decide)
    (bigLo6_0 η) 7936 st (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
  simpa using (show ∃ V:ℕ,64≤ V∧V≤7936∧Axis S 1 (1*256) c (d+1*(256*d)) V from by
    obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
    exact ⟨V,l,u,a⟩)


private theorem digit52 {x y u v n:ℕ} (a:u<n) (b:v<n)
    (eq:x*n+u=y*n+v):x=y∧u=v:=by
  have e:x=y:=by
    rcases lt_trichotomy x y with l|e|g
    · have h:=Nat.mul_le_mul_right n (show x+1≤y by omega)
      rw [Nat.add_mul,one_mul] at h
      omega
    · exact e
    have h:=Nat.mul_le_mul_right n (show y+1≤x by omega)
    rw [Nat.add_mul,one_mul] at h
    omega
  rw [e] at eq
  exact ⟨e,by omega⟩

private theorem sep52 {m n l k D T V:ℕ}
    (s₁:k<V) (s₂:l*V+k<T) (s₃:n*T+l*V+k<D):
    Function.Injective (fun z : Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
      z.1.val*D + z.2.1.val*T + z.2.2.1.val*V + z.2.2.2.val):=by
  rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
  dsimp only at eq
  have ha:=Nat.mul_le_mul_right V (show a.val≤l by omega)
  have ha':=Nat.mul_le_mul_right V (show a'.val≤l by omega)
  have hj:=Nat.mul_le_mul_right T (show j.val≤n by omega)
  have hj':=Nat.mul_le_mul_right T (show j'.val≤n by omega)
  simp only [Nat.add_assoc] at eq
  obtain ⟨ei,ej⟩:=digit52 (by omega) (by omega) eq
  obtain ⟨ej,ea⟩:=digit52 (by omega) (by omega) ej
  obtain ⟨ea,ex⟩:=digit52 (by omega) (by omega) ea
  ext <;> dsimp only <;> omega

theorem price64mid (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
    (limit:S.U.natDegree≤6528):Cut S ((3*S.U.natDegree+11880-64*S.e.natDegree)/6):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤50:=by omega
  by_cases dt:S.U.natDegree=256*S.e.natDegree+128
  · obtain ⟨u,v⟩:=f.axes rfl dt cc
    apply grid u v (flat S) 7 63 0 127 137 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt4:S.U.natDegree=256*S.e.natDegree+4096
  · by_cases big:3≤S.e.natDegree
    · let c:=S.e.natDegree+p.natDegree
      apply f.smallSquare c (3*c) _ (by unfold c;omega) (by unfold c;omega)
        (by rw [f.jd];unfold c;omega) (by decide) (by rw [f.jd];unfold c;omega) (by omega)
    have cc':S.e.natDegree+max S.e.natDegree p.natDegree≤20:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt4 cc'
    obtain ⟨V,lV,uV,w⟩:=step6 η f rfl cc' (by omega) dt4
    by_cases sm:V≤255
    · apply grid u v w 1 1 5 31 5 _ (by decide) (by rw [f.len];decide)
        (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
    apply grid u v w 1 1 1 255 6 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1:=by omega
      have hk':k'.val=0∨k'.val=1:=by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  let t₀:=S.U.natDegree-256*S.e.natDegree
  have dt':S.U.natDegree=256*S.e.natDegree+t₀:=by unfold t₀;omega
  have lo:256≤t₀:=by omega
  have hi:2*t₀≤7680∨8704≤2*t₀:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt' cc
  apply grid u v (flat S) 1 2 0 255 5 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hj:j.val=0∨j.val=1∨j.val=2:=by omega
    have hj':j'.val=0∨j'.val=1∨j'.val=2:=by omega
    rcases hj with hj|hj|hj <;> rcases hj' with hj'|hj'|hj' <;>
      simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

theorem price64big (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
    (lo:8192≤S.U.natDegree) (hi:S.U.natDegree<9216):Cut S ((8900+S.U.natDegree)/3):=by
  have t:=f.top
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤70:=by omega
  by_cases dt:S.U.natDegree=256*S.e.natDegree+128
  · obtain ⟨u,v⟩:=f.axes rfl dt cc
    apply grid u v (flat S) 7 63 0 127 106 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt8:S.U.natDegree=256*S.e.natDegree+8192
  · have cc':S.e.natDegree+max S.e.natDegree p.natDegree≤38:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt8 cc'
    obtain ⟨V,lV,uV,w⟩:=step6big η f rfl cc' (by omega) dt8
    by_cases sm:V≤255
    · apply grid u v w 1 0 2 63 2 _ (by decide) (by rw [f.len];decide)
        (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
    apply grid u (flat S) w 1 0 1 255 3 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1:=by omega
      have hk':k'.val=0∨k'.val=1:=by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  let t₀:=S.U.natDegree-256*S.e.natDegree
  have dt':S.U.natDegree=256*S.e.natDegree+t₀:=by unfold t₀;omega
  have ha:256≤t₀:=by omega
  have hb:t₀≤7936∨8448≤t₀:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt' cc
  apply grid u v (flat S) 1 1 0 210 3 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hj:j.val=0∨j.val=1:=by omega
    have hj':j'.val=0∨j'.val=1:=by omega
    rcases hj with hj|hj <;> rcases hj' with hj'|hj' <;>
      simp only [hj,hj'] at eq <;> ext <;> dsimp only <;> omega
  · omega
  · decide

local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
private def w7:List BF64:=[elt 3749696054181710260,elt 7573532065838105382,elt 12873321131225831073]
private theorem wH7:readVec η 6 w7 Hi=1:=by
  rw [read_linear,show dot 6 w7 high7=1 by decide +kernel,map_one]
private theorem wL7_0:readVec η 6 w7 (Lo^(2^0))=0:=by
  rw [linear_shift,read_linear,show dot 6 w7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem wL7_1:readVec η 6 w7 (Lo^(2^1))=0:=by
  rw [linear_shift,read_linear,show dot 6 w7 (shift 1 low7)=0 by decide +kernel,map_zero]

private theorem step7_2048 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
    (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=512*S.e.natDegree+2048):
    ∃ V:ℕ,64≤ V∧(V≤1536∨2560≤ V∧V≤3584)∧Axis S 1 (2*512) c (d+2*(512*d)) V:=by
  have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
  have st:=f.start (sparse_linear η high7) hd (wH7 η) 2
  have st1:=f.reduce (sparse_linear η low7) dt 1 (by decide)
    (wL7_1 η) 3584 st (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  by_cases sm:Offset S 512 2 Hi η w7 2048
  · have st0:=f.reduce (sparse_linear η low7) dt 0 (by decide)
        (wL7_0 η) 1536 sm (by decide) (by decide) (by
          intro m lo hi
          exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
    obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
    exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.finish ed cc pd (by decide) st1
  refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
  by_contra! hV
  exact sm (off.skip 2048 hV (by
    intro m lo hi
    exact ⟨by omega,power_gap 11 m lo (by omega)⟩))

private theorem step7_4096 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
    (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
    (dt:S.U.natDegree=512*S.e.natDegree+4096):
    ∃ V:ℕ,64≤ V∧V≤3584∧Axis S 1 (1*512) c (d+1*(512*d)) V:=by
  have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
  have st:=f.start (sparse_linear η high7) hd (wH7 η) 1
  have st0:=f.reduce (sparse_linear η low7) dt 0 (by decide)
    (wL7_0 η) 3584 st (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,by omega,a⟩


private theorem start1024 (f:Frame S 512 4096 Hi Lo p)
    (dt:S.U.natDegree=512*S.e.natDegree+1024):
    Offset52 S 512 4 Hi η vec7 2048:=by
  have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
  have a:Pattern 2048 (denom S 4) (denom S 4*Hi) Hi:=by
    rw [denom,f.len,←pow_mul]
    exact pattern_pow S.e Hi 11 (sparse_linear η high7)
  have b:Pattern 2048 (denom S 4) (jet S 4 (2^2)) (Lo^(2^2)):=by
    have e:jet S 4 (2^2)=denom S 4*Lo^(2^2)+p^(2^11):=by
      rw [jet,show 4-2^2=0 by decide,pow_zero,one_mul,f.eu,add_pow_char_pow _ _ 2,
        mul_pow,denom,←pow_mul p,f.len,mul_comm (Lo^(2^2))]
      rfl
    rw [e]
    have ev:Pattern 2048 (denom S 4) (p^(2^11)) 0:=by
      refine ⟨fun i _ ne=> False.elim (ne (coeff_zero _)),?_⟩
      intro i ni
      rw [coeff_zero,mul_zero]
      apply pure_coeff
      rw [denom_deg,f.len]
      omega
    have al:Pattern 2048 (denom S 4) (denom S 4*Lo^(2^2)) (Lo^(2^2)):=by
      rw [denom,f.len,←pow_mul]
      exact pattern_pow S.e _ 11 ((sparse_linear η low7).twist 2)
    simpa only [add_zero] using al.add ev
  obtain ⟨z,u⟩:=a.cancel b 2048 4096
    (natDegree_mul_le.trans (Nat.add_le_add_left hd _)) (f.jet_deg dt (by decide))
    (by decide) (by intro m lo hi;exact ⟨by omega,power_gap 11 m lo hi⟩)
  refine ⟨C z*jet S 4 (2^2),Hi+C z*(Lo^(2^2)),(f.jet_pack (by decide)).scale z,
    (f.pattern (sparse_linear η high7) 4).add ((f.jet_pattern (sparse_linear η low7) 2 4 (by decide)).scale z),?_,u⟩
  rw [read_add,hi7,read_scale,lo7_2,mul_zero,add_zero]

private theorem step7_1024 (f:Frame S 512 4096 Hi Lo p)
    (ed:S.e.natDegree=0) (dt:S.U.natDegree=512*S.e.natDegree+1024):
    ∃ V:ℕ,32≤V∧(V≤512∨V=1536)∧Axis S 1 (4*512) 2 (0+4*(512*0)) V:=by
  have t:=f.top
  have cc:0+max 0 p.natDegree≤2:=by omega
  have pd:p.natDegree<32:=by omega
  have st:=start1024 η f dt
  have st1:=f.reduce52 (sparse_linear η low7) dt 1 (by decide)
    (lo7_1 η) 1536 st (by decide) (by decide) (by
      intro m lo hi
      exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  by_cases sm:Offset52 S 512 4 Hi η vec7 1024
  · have st0:=f.reduce52 (sparse_linear η low7) dt 0 (by decide)
        (lo7_0 η) 512 sm (by decide) (by decide) (by
          intro m lo hi
          exact ⟨by omega,power_gap 9 m lo hi⟩)
    obtain ⟨V,l,u,_,ax⟩:=f.finish52 ed cc pd (by decide) st0
    exact ⟨V,l,Or.inl u,ax⟩
  obtain ⟨V,l,u,off,ax⟩:=f.finish52 ed cc pd (by decide) st1
  refine ⟨V,l,Or.inr ?_,ax⟩
  by_contra! ht
  exact sm (off.skip 1024 (show V<1536 by omega) (by
    intro m lo hi
    exact ⟨by omega,power_gap 10 m lo (by omega)⟩))


theorem price128 (f:Frame S 512 4096 Hi Lo p) (M:ℕ)
    (level:S.U.natDegree≤4352 ∧ S.U.natDegree+680≤2*M+1 ∨
       4608≤S.U.natDegree ∧ S.U.natDegree<5376 ∧ S.U.natDegree+520≤2*M+1):Cut S M:=by
  have t:=f.top
  by_cases dt256:S.U.natDegree=512*S.e.natDegree+256
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤18:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt256 cc
    apply grid u v (flat S) 2 15 0 255 42 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt512:S.U.natDegree=512*S.e.natDegree+512
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤19:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt512 cc
    apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt1024:S.U.natDegree=512*S.e.natDegree+1024
  · by_cases zero:S.e.natDegree=0
    · have cc:0+max 0 p.natDegree≤2:=by omega
      obtain ⟨u,v⟩:=f.axes zero (show S.U.natDegree=512*0+1024 by omega) cc
      obtain ⟨V,lV,uV,w⟩:=step7_1024 η f zero dt1024
      apply grid u v w 2 3 1 31 20 _ (by decide)
        (by rw [f.len];decide)
      · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
        dsimp only at eq
        have hk:k.val=0∨k.val=1:=by omega
        have hk':k'.val=0∨k'.val=1:=by omega
        rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
          simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
      · omega
      · decide
    by_cases one:S.e.natDegree=1
    · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
      obtain ⟨u,v⟩:=f.axes rfl dt1024 cc
      apply grid u v (flat S) 7 3 0 1023 31 _ (by decide)
        (by rw [f.len];decide)
      · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
        dsimp only at eq
        ext <;> dsimp only <;> omega
      · omega
      · decide
    have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤18:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt1024 cc
    apply grid u v (flat S) 3 3 0 1023 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt1536:S.U.natDegree=512*S.e.natDegree+1536
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤17:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt1536 cc
    apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt2048:S.U.natDegree=512*S.e.natDegree+2048
  · by_cases big:4≤S.e.natDegree
    · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤16:=by omega
      obtain ⟨u,v⟩:=f.axes rfl dt2048 cc
      apply grid u v (flat S) 7 1 0 2047 15 _ (by decide)
        (by rw [f.len];decide)
      · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
        dsimp only at eq
        ext <;> dsimp only <;> omega
      · omega
      · decide
    have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt2048 cc
    obtain ⟨V,lV,uV,w⟩:=step7_2048 η f rfl cc (by omega) dt2048
    by_cases sm:V≤511
    · apply grid u v w 1 1 3 63 9 _ (by decide) (by rw [f.len];decide)
        (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
    apply grid u v w 2 1 1 511 11 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1:=by omega
      have hk':k'.val=0∨k'.val=1:=by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt2560:S.U.natDegree=512*S.e.natDegree+2560
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤15:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt2560 cc
    apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt3072:S.U.natDegree=512*S.e.natDegree+3072
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤14:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt3072 cc
    apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt3584:S.U.natDegree=512*S.e.natDegree+3584
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤13:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt3584 cc
    apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt4096:S.U.natDegree=512*S.e.natDegree+4096
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤12:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt4096 cc
    obtain ⟨V,lV,uV,w⟩:=step7_4096 η f rfl cc (by omega) dt4096
    by_cases sm:V≤511
    · apply grid u v w 1 0 4 63 5 _ (by decide) (by rw [f.len];decide)
        (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
    apply grid u v w 3 0 1 511 7 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      have hk:k.val=0∨k.val=1:=by omega
      have hk':k'.val=0∨k'.val=1:=by omega
      rcases hk with hk|hk <;> rcases hk' with hk'|hk' <;>
        simp only [hk,hk'] at eq <;> ext <;> dsimp only <;> omega
    · omega
    · decide
  by_cases dt4608:S.U.natDegree=512*S.e.natDegree+4608
  · have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤11:=by omega
    obtain ⟨u,v⟩:=f.axes rfl dt4608 cc
    apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
      (by rw [f.len];decide)
    · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
      dsimp only at eq
      ext <;> dsimp only <;> omega
    · omega
    · decide
  have dt5120:S.U.natDegree=512*S.e.natDegree+5120:=by omega
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt5120 cc
  apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
    (by rw [f.len];decide)
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext <;> dsimp only <;> omega
  · omega
  · decide

end

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
