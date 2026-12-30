import ProximityPrize.SubmissionBinaryLower.ZFlat64
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAYm
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Hi" => linear η AAZ
local notation "Lo" => linear η ABx
private def vec:List BF64:=[HE 10791671675667486613,HE 15333871742774600047,
 HE 4559076489600499328,HE 13685908500578007561]
private theorem IfQ:AUS η 4 vec Hi=1:=by
 rw[ui0,show dot 4 vec AAZ=1 by decide+kernel,map_one]
private theorem Ii2 (k:ℕ) (hk:k<=2):AUS η 4 vec (Lo^(2^k))=0:=by
 rw[ujc,ui0]
 have z:dot 4 vec (shift k ABx)=0:=by interval_cases k<;>decide+kernel
 rw[z,map_zero]
private theorem GTn {a b c:ℕ} {q:F[X]} (pk:ABj S a b c q)
 (ed:S.e.natDegree=0) (en:S.e≠0):ABj S 0 0 c q:=by
 let u:=S.e.coeff 0
 have ec:S.e=C u:=eq_C_of_natDegree_eq_zero ed
 have un:u≠0:=by intro z;apply en;rw[ec,z,C_0]
 obtain ⟨W,dw,h⟩:=pk
 refine ⟨C (C ((u^a)⁻¹*u^b))*W,(natDegree_C_mul_le ..).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have eq:=h R σ x y nil hJ hU he
 rw[ec,eval₂_C] at eq
 rw[pow_zero,one_mul,one_mul,map_mul,Ept,map_mul,map_pow,mul_assoc,<-eq]
 rw[<-mul_assoc,<-map_pow σ u a,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ un),map_one,one_mul]
private def Clean (q:F[X]):Prop:=
 ∀ i,128< i ->¬256∣i ->q.coeff i=0
private theorem Clean.addScaled {x y:F[X]} (a:Clean x) (b:Clean y) (z:F):
 Clean (x+C z*y):=by
 intro i hi ni
 rw[coeff_add,coeff_C_mul,a i hi ni,b i hi ni,mul_zero,add_zero]
private theorem Clean.multiple {q:F[X]} (c:Clean q) (hi:128<q.natDegree):
 256∣q.natDegree:=by
 by_contra ne
 have nz:q≠0:=by intro z;rw[z,natDegree_zero] at hi;omega
 exact leadingCoeff_ne_zero.mpr nz (c _ hi ne)
private theorem GSN (xs:List BF64):Clean (linear η xs):=by
 intro i hi ni
 by_contra ne
 obtain ⟨j,rfl⟩:=usv η xs i ne
 have j8:8<=j:=by
  by_contra! lo
  interval_cases j<;>norm_num at hi
 exact ni (pow_dvd_pow 2 j8)
private theorem basis (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=2048):
 ABj S 0 0 8 S.J/\ Clean S.J/\ AUS η 4 vec S.J≠0/\
 ABj S 0 0 0 S.U/\
 (∀ k:ℕ,k<=2 ->Clean (S.U^(2^k))/\ AUS η 4 vec (S.U^(2^k))=0):=by
 have h:=f.top
 have pd:p.natDegree<=8:=by omega
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=8:=by omega
 obtain ⟨pj,_,pu,_⟩:=f.pack cc
 refine ⟨GTn pj ed f.en,?_,?_,GTn pu ed f.en,?_⟩
 . intro i hi ni
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,coeff_add,coeff_C_mul,
     GSN η AAZ i hi ni,coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),mul_zero,zero_add]
 . have small:AUS η 4 vec p=0:=by
    rw[<-B4v η 4 vec]
    apply B88
    intro j lo hi
    have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
    rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
   rw[f.ej,eq_C_of_natDegree_eq_zero ed,mul_comm,BSA,BQg,IfQ,small,mul_one,add_zero]
   intro z
   exact f.en (by rw[eq_C_of_natDegree_eq_zero ed,z,C_0])
 . intro k hk
   let u:=S.e.coeff 0
   have form:S.U^(2^k)=C ((u^256)^(2^k))*Lo^(2^k)+(p^(2^k))^(2^8):=by
    rw[f.eu,f.len,show S.e=C u from eq_C_of_natDegree_eq_zero ed,<-map_pow (C:F→+*F[X]) u 256,mul_comm Lo,
     add_pow_char_pow _ _ 2,mul_pow,<-map_pow (C:F→+*F[X]) (u^256),<-pow_mul p 256,<-pow_mul p (2^k),Nat.mul_comm 256]
    try rfl
   rw[form]
   constructor
   .intro i hi ni
    rw[coeff_add,coeff_C_mul,Cwx _ 8 i ni,ujc,GSN η _ i hi ni,mul_zero,add_zero]
   .rw[BSA,BQg,Ii2 η k hk,mul_zero,zero_add,<-B4v η 4 vec]
    apply B88
    intro j lo hi
    have h:j<8:=hi
    rw[coeff_zero,Cwx _ 8 _ (by interval_cases j<;>decide)]
private theorem lower {q:F[X]} (r:AUS η 4 vec q≠0):16<=q.natDegree:=by
 by_contra! h
 apply r
 rw[<-B4v η 4 vec]
 apply B88
 intro j lo hi
 have b:16<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
 rw[coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
private theorem Erg (x y:F[X]) (d:ℕ) (hx:x.natDegree=d) (hy:y.natDegree=d) (pos:0<d):
 ∃ z:F,z≠0/\ (x+C z*y).natDegree<d:=by
 have xn:x≠0:=by intro n;rw[n,natDegree_zero] at hx;omega
 have yn:y≠0:=by intro n;rw[n,natDegree_zero] at hy;omega
 refine ⟨-x.leadingCoeff/y.leadingCoeff,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr xn))
   (leadingCoeff_ne_zero.mpr yn),?_⟩
 let z:= -x.leadingCoeff/y.leadingCoeff
 have le:(x+C z*y).natDegree<=d:=
  (natDegree_add_le ..).trans (max_le hx.le ((natDegree_C_mul_le ..).trans hy.le))
 change (x+C z*y).natDegree<d
 by_contra! h
 have eq:=le_antisymm le h
 have nz:x+C z*y≠0:=by intro u;rw[u,natDegree_zero] at eq;omega
 apply leadingCoeff_ne_zero.mpr nz
 rw[leadingCoeff,eq,coeff_add,coeff_C_mul,show x.coeff d=x.leadingCoeff by rw[<-hx];rfl,
   show y.coeff d=y.leadingCoeff by rw[<-hy];rfl]
 exact (congrArg (x.leadingCoeff+·) (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr yn))).trans (add_neg_cancel _)
private theorem AMB (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=2048)
 (x:F[X]) (cx:Clean x) (dx:x.natDegree=6144):
 ∃ z:F,4224<=(x+C z*S.U^3).natDegree/\ (x+C z*S.U^3).natDegree<=5888:=by
 obtain ⟨z,nz,dz⟩:=Erg x (S.U^3) 6144 dx (by rw[natDegree_pow,dy]) (by decide)
 let y:=Lo*S.e^256
 have yl:y.natDegree=128:=by
  have dl:(Lo).natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have ln:Lo≠0:=by intro h;rw[h,natDegree_zero] at dl;omega
  unfold y
  rw[natDegree_mul ln (pow_ne_zero _ f.en),natDegree_pow,ed,dl]
 have yt:y≠0:=by intro h;rw[h,natDegree_zero] at yl;omega
 have d:(S.U^2*y).natDegree=4224:=by
  rw[natDegree_mul (pow_ne_zero _ f.un) yt,natDegree_pow,dy,yl]
 have dc:(y^2*p^256).natDegree<=2304:=by
  apply natDegree_mul_le.trans
  have:=f.top
  rw[natDegree_pow,natDegree_pow,yl]
  omega
 have u:S.U=y+p^256:=by rw[f.eu,f.len]
 have cub:S.U^3=S.U^2*y+y^2*p^256+(p^3)^(2^8):=by
  rw[show S.U^3=S.U^2*S.U from pow_succ ..]
  nth_rw 2 [u]
  rw[mul_add,add_assoc]
  congr 1
  rw[u,add_pow_char _ _ 2,add_mul]
  rw[<-pow_mul p 256 2,<-pow_add,<-pow_mul p 3]
  try rfl
 have kill (i:ℕ) (hi:4224<=i) (ni:¬256∣i):
   (x+C z*S.U^3).coeff i=z*(S.U^2*y).coeff i:=by
  rw[coeff_add,coeff_C_mul,cub,coeff_add,coeff_add,cx i (by omega) ni,
   coeff_eq_zero_of_natDegree_lt (show (y^2*p^256).natDegree< i by omega),
   Cwx _ 8 _ ni,add_zero,add_zero,zero_add]
 refine ⟨z,?_,?_⟩
 . by_contra! small
   have g:=kill 4224 le_rfl (by decide)
   rw[coeff_eq_zero_of_natDegree_lt small,<-d] at g
   exact mul_ne_zero nz (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 f.un) yt)) g.symm
 . by_contra! high
   have g:=kill (x+C z*S.U^3).natDegree (by omega) (by omega)
   rw[coeff_eq_zero_of_natDegree_lt (show (S.U^2*y).natDegree<(x+C z*S.U^3).natDegree by omega),
     mul_zero] at g
   have nn:x+C z*S.U^3≠0:=by intro o;rw[o,natDegree_zero] at high;omega
   exact leadingCoeff_ne_zero.mpr nn g
private theorem EGq (u:AXS S 0 0 0 0 2048) (len:S.ℓ=256)
 {x:F[X]} (pk:ABj S 0 0 8 x) (dx:16<=x.natDegree)
 (sep:x.natDegree<=1920 \/2176<=x.natDegree/\ x.natDegree<=3968 \/
   4224<=x.natDegree/\ x.natDegree<=6016 \/6272<=x.natDegree/\ x.natDegree<=7936):
 Cut S 1112:=by
 have nz:x≠0:=by intro n;rw[n,natDegree_zero] at dx;omega
 have a:AXS S 0 0 8 0 x.natDegree:=
  ⟨(flat S).1.raise (by decide),x,nz,by rw[zero_add],pk⟩
 by_cases small:x.natDegree<128
 . apply oD u a (flat S) 1 1 0 15 2 _ (by decide) (by rw[len];decide)
   . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
     dsimp only at eq
     have hj:j.val=0\/j.val=1:=by omega
     have hj':j'.val=0\/j'.val=1:=by omega
     rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
      simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
   . omega
   . decide
 apply oD u a (flat S) 133 1 0 127 252 _ (by decide) (by rw[len];decide)
 . rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 . omega
 . decide
theorem X7 (f:Frame S 256 8192 Hi Lo p) (ed:S.e.natDegree=0) (dy:S.U.natDegree=2048):
 Cut S 1112:=by
 obtain ⟨pj,cj,rj,pu,cu⟩:=basis η f ed dy
 have u:AXS S 0 0 0 0 2048:=⟨(flat S).1,S.U,f.un,dy,pu⟩
 have go (x:F[X]) (px:ABj S 0 0 8 x) (cx:Clean x) (rx:AUS η 4 vec x≠0)
   (k:ℕ) (hk:k<=2) (dx:x.natDegree=2^k*2048):
   ∃ y:F[X],ABj S 0 0 8 y/\ Clean y/\ AUS η 4 vec y≠0/\ y.natDegree<2^k*2048:=by
  obtain ⟨z,_,dz⟩:=Erg x (S.U^(2^k)) _ dx (by rw[natDegree_pow,dy]) (by positivity)
  obtain ⟨c,r⟩:=cu k hk
  have pk:ABj S 0 0 0 (S.U^(2^k)):=by simpa using pu.pow (2^k)
  refine ⟨_,px.add ((pk.scale z).raise (by decide)),cx.addScaled c z,?_,dz⟩
  rw[BSA,BQg,r,mul_zero,add_zero];exact rx
 obtain ⟨x,px,cx,rx,dx⟩:=go S.J pj cj rj 2 (by decide) (by rw[f.jd,ed];decide)
 have interval (y:F[X]) (c:Clean y):y.natDegree<=128 \/256∣y.natDegree:=by
  by_cases b:128<y.natDegree
  .exact Or.inr (c.multiple b)
  exact Or.inl (by omega)
 have ix:=interval x cx
 by_cases Qm:x.natDegree=6144
 . obtain ⟨z,l,r⟩:=AMB η f ed dy x cx Qm
   have v:ABj S 0 0 0 (S.U^3):=pu.pow 3
   exact EGq u f.len (px.add ((v.scale z).raise (by decide))) (by omega) (by omega)
 by_cases top:x.natDegree>4096
 . exact EGq u f.len px (by omega) (by omega)
 obtain ⟨y,py,cy,ry,dy'⟩:∃ y:F[X],ABj S 0 0 8 y/\ Clean y/\ AUS η 4 vec y≠0/\ y.natDegree<4096:=by
  by_cases d:x.natDegree=4096
  .exact go x px cx rx 1 (by decide) d
  exact ⟨x,px,cx,rx,by omega⟩
 have iy:=interval y cy
 by_cases lo:y.natDegree=2048
 . obtain ⟨z,pz,cz,rz,dz⟩:=go y py cy ry 0 (by decide) lo
   have iz:=interval z cz
   exact EGq u f.len pz (lower η rz) (by omega)
 exact EGq u f.len py (lower η ry) (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ucG.uAYm
end EarlierProof
