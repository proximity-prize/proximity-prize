import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQa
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
private def _cfg:UgZCore.Cfg :=
  ⟨4800,3000,1380,1200,1,14235,26235,28276272003,250478824,603137547,603263547,0x52619e72dbac8000,false,0,3,
   ⟨true,958,10901653036,166,135,427950,9838679858,20738235742,0,0⟩,⟨true,958,10901653036,166,135,427950,9838679858,36558234064,0,0⟩,
   42715118,368086848806,4502249500,0x55b3a94b44bdf5a,0xdf2134c451b56e0bbc,0x406ea418a871e603e,70844020882000,6754499249500,
   42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500,
   52038721900,0xcc494de04a62,52025578600,0xcc371688b61a,52001281900,0xcc16e99c0316,52063031201,0xcc6980fb111e,52001281900,0xcc16e99c0316,91295568790,475537296877190,91206267069,474917337023392,85527002500,435471746623250,85410029497,434675651528758⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA43,uA42,uA4z,uA45,uA4z,uA6J,uA6I,uA57,uA55⟩
private lemma _aw : _cfg.checkAW 18072190125 3000 18066947250 2999 19964075519 (-2760) (-360) (-2758) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x18dd59a359c63358798) 0x5b78ab7f893ad0 0xd0392ed808f8de 0x6819815f19391e (-0x65d41d8841950c) 2417811901514 (-0x9a46a1a5df804) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x18de250bd11c8d10db4) 0x5b78ab2164250c 0xd03999137bc590 0x6819ec05b6a6a8 (-0x65d27fe3648044) 2875205079892 (-0x9a490d993c570) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x18deb880cefe1c90178) 0x5b7884622e57a0 0xd03a041233b290 0x681a57046e93a8 (-0x65d271eeb0af44) 3334412079892 (-0x9a443513b93f8) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x31bab3460283d7ca8c2) 0xb6f156fc87142c 0x1a0725daa472caa 0xd03302bb4d2722 (-0xcba83b0dae055c) 4835623799764 (-5428100808001000) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x31bc4a16f1308b3b4fa) 0xb6f156403ce8a4 0x1a07332212cc60e 0xd033d808880236 (-0xcba4ffc3f3dbcc) 5750410156520 (-5428433641464000) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x31bd7100ecf3aa39c82) 0xb6f108c1d14dcc 0x1a074081e9ca00e 0xd034ae05f7dc36 (-0xcba4e3da8c39cc) 6668824156520 (-5427767641538000) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:285098*1000000<=1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
