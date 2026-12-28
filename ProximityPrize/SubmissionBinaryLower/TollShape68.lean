import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace ufN
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
def ufI (lite:Bool):ℕ:=if lite then 1050 else 1642
end ufN
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitRowShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Fixed
theorem x3y (f:ℕ->ℕ) (n k r a:ℕ) (size:8*n+k=8785) (bound:∀j∈Finset.range 19590,f j<=4400)
  (start:∀i<10805,f i=0)
  (mid:∀i<8*n,f (10805+i)=r*(i/8+1))
  (last:∀i< k,f (10805+(8*n+i))=a):
  (∑i∈Finset.range 19590,(4400-f i))+r*(4*n*(n+1))+k*a=19590*4400:=by
 have eq:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=10805+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10805) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[←kpx,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,←eq,←Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(4400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem Kam (d l:ℕ) (le:l<=d):
  Fintype.card (uru 2200 10789 d l)=63012400*(d-l)+58587264*l:=by
 have lo:(∑i∈Finset.range 19590,(4400-kpf 2200 10789 i))=63012400:=by
  have:=x3y (kpf 2200 10789) 879 1753 5 4400 (by decide)
   (by intros;unfold kpf kp9;omega)
   (by intros;unfold kpf kp9;omega) (by intros;unfold kpf kp9;omega)
   (by intros;unfold kpf kp9;omega)
  exact (show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=19590*4400->u=63012400 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 19590,(4400-kpm 2200 10789 i))=58587264:=by
  have:=x3y (kpm 2200 10789) 628 3761 7 4400 (by decide)
   (by intros;unfold kpm kp9;omega)
   (by intros;unfold kpm kp9;omega) (by intros;unfold kpm kp9;omega)
   (by intros;unfold kpm kp9;omega)
  exact (show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=19590*4400->u=58587264 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-u6i 2200 10789 k d l
 rw[Fin.sum_univ_eq_sum_range f,←lo,←hi,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:kpf 2200 10789 i<=kpm 2200 10789 i/\kpm 2200 10789 i<=4400:=by
  unfold kpf kpm kp9;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem Kan (d:ℕ):Fintype.card (kpn 2200 10789 d)=64670522*d:=by
 unfold kpn
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,←Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-urf 2200 10789 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (10790+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 10790,f k)=10790*4400:=by
  calc
   _ = ∑_∈Finset.range 10790,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (10790+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1317,f (10790+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f urf uwe;omega
 have rest:(∑k∈Finset.range 7480,(f (10790+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact kpz 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=kpq 3740
 omega
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitCountShape68
section UnitTollShape68
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
open uht
namespace uiv
section
def A48:ℕ:=1476900
end
section
private theorem uow:
  JrG 1048575 2200 10790 2201 =
   ![2423301,3554174800,0,0xd3d85373b6508,0x5559d3ff4aa006d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAe5:
  JrG 1048575 2200 10790 10789 =
   ![21321195,126286549530,0,0x1d6741a79ad2cbe,0x343ea62f881fcf960e,0,0,0]:=by
 apply udB 1048575 2200 10790 2201 4294 0 2200 0 2201 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 2200 10790 10790 =
   ![21323395,126310285330,0,0x1d68abd579e15f2,0x3442602d7bb9e3d292,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,JrM,uAe5]
 decide +kernel
private theorem uoy:
  moments 1048575 2200 10790 =
   (21323395,126310285330,0x1d68abd579e15f2,0x3442602d7bb9e3d292):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 2199 10785 2200 =
   ![2421100,3549332600,0,0xd38e70a2a394c,0x553224abff102f32,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAe4:
  JrG 1048575 2199 10785 10784 =
   ![21301608,126112152428,0,0x1d5cdc91b0b0154,0x3425fde5125bd22d4e,0,0,0]:=by
 apply udB 1048575 2199 10785 2200 4292 0 2199 0 2200 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 2199 10785 10785 =
   ![21303807,126135866444,0,0x1d5e466a77c4837,0x3429b691ce7f9c47ae,0,0,0]:=by
 rw[show (10785:ℕ)=10784+1 by decide,JrM,uAe4]
 decide +kernel
private theorem uov:
  moments 1048575 2199 10785 =
   (21303807,126135866444,0x1d5e466a77c4837,0x3429b691ce7f9c47ae):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*10789<=W) (r:q*10789<=T+1):
  (YQd 1048575 W 2200 q T 10789 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
    (((T:ℤ)+1)*0x1d68abd579e15f2-q*0x3442602d7bb9e3d292):=by
 have ss:=ulF 1048575 W 2200 q T 10789 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*10784<=W-WF) (r:q*10784<=T-H+1):
  (YQd 1048575 (W-WF) 2199 q (T-H) 10784 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
    (((T:ℤ)-H+1)*0x1d5e466a77c4837-q*0x3429b691ce7f9c47ae):=by
 have cs:=ulF 1048575 (W-WF) 2199 q (T-H) 10784 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
theorem ulu:
  Jcl 0 2200=0/\JQS 0 2200=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ult:
  Jcl 0 2199=0/\JQS 0 2199=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulx:
  Jcl 3600 2200=21585108100/\JQS 3600 2200=69428241810650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulw:
  Jcl 3599 2199=21564228100/\JQS 3599 2199=69338360023150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulv:
  Jcl 3598 2199=21550814999/\JQS 3598 2199=69281394064652:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulz:
  Jcl 3791 2200=24229502336/\JQS 3791 2200=80910975558910:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uly:
  Jcl 3789 2199=24192537145/\JQS 3789 2199=80746492755790:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul1:
  Jcl 4300 2200=32060643450/\JQS 4300 2200=0x6afa168aa716:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul0:
  Jcl 4297 2199=31999713047/\JQS 4297 2199=0x6ab48e73a866:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
variable {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
section
abbrev Data (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]):=
 ub7.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
end
section
noncomputable def exceptional:=(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card
theorem part (kcap:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let a8:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have a7:count f.k 0+count f.k 1+count f.k 3+(regular f).card+a8.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have a9:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[a9] at hs
  exact hs
 exact a7
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor (kcap:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
end
end
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitTollShape68
