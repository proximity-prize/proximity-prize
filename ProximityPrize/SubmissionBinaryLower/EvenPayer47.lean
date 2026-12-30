import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAYV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma uDcM:affineMoments 1048575 2708 17065 2709 = ![3670695,6626828040,0,6948722898628980,0xc3e11be7674993a9,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDby:affineMoments 1048575 2708 17065 17065 = ![42553921,391045845478,0,0x5b0c1f90b4086f6,0xfec30542ca9bb680e9,0,0,0]:=udB_m uDcM (by decide +kernel)
private lemma uDbz:affineMoments 1048575 2708 17065 17066 = ![42556629,391092057498,0,0x5b0ee0b438775c4,0xfece7f0d540c1b42e7,0,0,0]:=udB_s uDby (by decide +kernel)
lemma ufc:affineMoments 1048575 2708 17065 19774 = ![46223261,456974711928,3311579350,0x6a65c92cff07ab8,0x1422ea28a191d1b72ca,0x3779e93164c6502cf,60996807483820,4484705876070]:=udB_t uDbz (by decide +kernel)
private lemma uBe8:affineMoments 1048575 2707 17061 2708 = ![3667986,6619492068,0,6941030585457066,0xc3971a6a8a6deee1,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBef:affineMoments 1048575 2707 17061 17062 = ![42531441,390765316604,0,0x5afb670a051eee1,0xfe8899bb05f8526d83,0,0,0]:=udB_m uBe8 (by decide +kernel)
private lemma uBes:affineMoments 1048575 2707 17061 19768 = ![46195365,456583436686,3307912718,0x6a4e76cbc438b67,0x141d3aed3f040034e10,0x3766b8737fa9c722f,60914385265800,4478086384002]:=udB_t uBef (by decide +kernel)
lemma ufa:affineMoments 1048575 2707 17061 19769 = ![46195365,456583436686,3307912718,0x6a4e76cbc438b67,0x141d3aed3f040034e10,0x3766b8737fa9c722f,60914385265800,4478086384002]:=udB_s uBes (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,865,11108760457,172,148,427937,8885381032,(if q=1 then 19992044337 else 35542503677),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5777 27897 29854986891 226155224 q (667984824*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA50:rankKerD 5777 2708=72528182913/\localMoment 5777 2708=350392814612307:=
 ubt.ubs' (by decide +kernel)
lemma uA5z:rankKerD 5777 2707=72506782245/\localMoment 5777 2707=350260959536331:=
 ubt.ubs' (by decide +kernel)
lemma uA5y:rankKerD 5776 2707=72479165068/\localMoment 5776 2707=350080268410973:=
 ubt.ubs' (by decide +kernel)
lemma uA51:rankKerD 5778 2708=72555814353/\localMoment 5778 2708=350573635064295:=
 ubt.ubs' (by decide +kernel)
lemma uA7L:rankKerD 7013 2708=110815059663/\localMoment 7013 2708=625065462059395:=
 ubt.ubs' (by decide +kernel)
lemma uA7K:rankKerD 7011 2707=110712581588/\localMoment 7011 2707=624299695627903:=
 ubt.ubs' (by decide +kernel)
lemma uA7W:rankKerD 7201 2708=117363727865/\localMoment 7201 2708=676507771640787:=
 ubt.ubs' (by decide +kernel)
lemma uA7S:rankKerD 7198 2707=117221733127/\localMoment 7198 2707=675413475527459:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5777,2708,1236,1424,1,17065,27897,29854986891,226155224,667871088,667984824,0x52619e72dbac8000,false,0,3,⟨true,865,11108760457,172,148,427937,8885381032,19992044337,0,0⟩,⟨true,865,11108760457,172,148,427937,8885381032,35542503677,0,0⟩,46223261,456974711928,3311579350,0x6a65c92cff07ab8,0x1422ea28a191d1b72ca,0x3779e93164c6502cf,60996807483820,4484705876070,46195365,456583436686,3307912718,0x6a4e76cbc438b67,0x141d3aed3f040034e10,0x3766b8737fa9c722f,60914385265800,4478086384002,72528182913,350392814612307,72506782245,350260959536331,72479165068,350080268410973,72555814353,350573635064295,72479165068,350080268410973,110815059663,625065462059395,110712581588,624299695627903,117363727865,676507771640787,117221733127,675413475527459⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA50,uA5z,uA5y,uA51,uA5y,uA7L,uA7K,uA7W,uA7S⟩
private lemma _aw : _cfg.checkAW 20733473475 2708 20728230600 2707 22245489383 (-2472) 376 (-2470) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1eaa83cd14aaea49d14) 0x6d9bd06b2a270e 73771367488613404 0x830841e10eede0 (-0x79ad8f41bc3ef4) 4206741274630 (-0x8b32512cb1b6a) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1eaaf4d96d825e09f60) 0x6d9bd005496535 73771699085847722 0x83088f8f9b20a8 (-0x79abd712c3b19a) 4539836622372 (-0x8b34191f89370) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1eab5b6802edb52c256) 0x6d9bb3861bed2f 73772034450676970 0x8308dda4e850e8 (-0x79abe2f335565a) 4874930120852 (-0x8b3088b878c7c) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x3d55079964284c10914) 0xdb37a0d3936b77 0x20c2d55ecec6422 73764601926465244 (-0xf35b1e8069fbd2) 8413482543660 (-4897543244629004) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x3d55e9b215d73390dac) 0xdb37a007d1e7c5 0x20c2df05664e53e 73765269208276076 (-0xf357ae2278e11e) 9079673239144 (-4897788030170136) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x3d56b6cf40ade1d5398) 0xdb37670976f7b9 0x20c2e8c80ff45be 73765939937934572 (-0xf357c5e35c2a9e) 9749860236104 (-4897298187757104) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:293734*1000000<=1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
