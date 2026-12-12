import ProximityPrize.SubmissionBinaryLower.R3NineLocatorArithmetic
import ProximityPrize.SubmissionBinaryLower.R3LocatorCoefficients6416
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option Elab.async false
def nineLow : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x2475e42db56f0e73#64),(BF64.ofBitVec 0xe50fb9e2a4a1585f#64),(BF64.ofBitVec 0x242a2b93ad08b51d#64),(BF64.ofBitVec 0x572a9b3e30ef6c7b#64)]
def nineRem0 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x2475e42db56f0e73#64),(BF64.ofBitVec 0xe50fb9e2a4a1585f#64),(BF64.ofBitVec 0x242a2b93ad08b51d#64),(BF64.ofBitVec 0x572a9b3e30ef6c7b#64),(BF64.ofBitVec 0xa761265b8d634b0f#64),(BF64.ofBitVec 0xf9ecbc039814e07b#64),(BF64.ofBitVec 0xacb087c653bde5f#64),(BF64.ofBitVec 0x4961f2681af9b645#64),(BF64.ofBitVec 0xa9c68f919c93a666#64),(BF64.ofBitVec 0x7db934ec39605bdc#64),(BF64.ofBitVec 0xb5f7bfd8016902af#64),(BF64.ofBitVec 0xc50b89ff47498719#64),(BF64.ofBitVec 0x3b73a8a5ef7196f1#64),(BF64.ofBitVec 0xc130b924721d86a2#64)]
theorem nineStep0 : joinNine tab21 ((twistNine nineLow 11).map (fun v => (BF64.ofBitVec 0x77517afd7c093d22#64)*v))=nineRem0++List.replicate 1 0 := by decide +kernel
def nineRem1 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x2475e42db56f0e73#64),(BF64.ofBitVec 0xe50fb9e2a4a1585f#64),(BF64.ofBitVec 0x242a2b93ad08b51d#64),(BF64.ofBitVec 0xe96223410eab3f13#64),(BF64.ofBitVec 0x18bb1e06ad1919da#64),(BF64.ofBitVec 0x6ab86c3bde92a31f#64),(BF64.ofBitVec 0xc3d386d9f3596993#64),(BF64.ofBitVec 0x57e779d139257aeb#64),(BF64.ofBitVec 0x40a66787498f7796#64),(BF64.ofBitVec 0xeea5864e2a1ea40f#64),(BF64.ofBitVec 0x814b7553065fa63c#64),(BF64.ofBitVec 0x1c5af31587c29f30#64),(BF64.ofBitVec 0x592bafe4390e61f3#64)]
theorem nineStep1 : joinNine nineRem0 ((twistNine nineLow 10).map (fun v => (BF64.ofBitVec 0x5f846de07ca8bb7b#64)*v))=nineRem1++List.replicate 1 0 := by decide +kernel
def nineRem2 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x2475e42db56f0e73#64),(BF64.ofBitVec 0xe50fb9e2a4a1585f#64),(BF64.ofBitVec 0xbd75e81dce4fe406#64),(BF64.ofBitVec 0x1c48c587262ef751#64),(BF64.ofBitVec 0x20a25aa065b20d74#64),(BF64.ofBitVec 0x9b090cb3416625e2#64),(BF64.ofBitVec 0x3447d24e19e11c77#64),(BF64.ofBitVec 0xc1f90dc86818187e#64),(BF64.ofBitVec 0xcc8736d5206babf6#64),(BF64.ofBitVec 0x70ed168b6949fd94#64),(BF64.ofBitVec 0x5bd4fa0fd02268cb#64),(BF64.ofBitVec 0x5e5bc5fe31438a21#64)]
theorem nineStep2 : joinNine nineRem1 ((twistNine nineLow 9).map (fun v => (BF64.ofBitVec 0xe15a922710ff0ff3#64)*v))=nineRem2++List.replicate 1 0 := by decide +kernel
def nineRem3 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x2475e42db56f0e73#64),(BF64.ofBitVec 0xd55831315a71ca52#64),(BF64.ofBitVec 0x81b4886fb6773df4#64),(BF64.ofBitVec 0x828f95d7d49cd171#64),(BF64.ofBitVec 0x9b7453461737487e#64),(BF64.ofBitVec 0x7db8cc65fa5c0273#64),(BF64.ofBitVec 0xd95a6881a1eb0775#64),(BF64.ofBitVec 0x7f3890b3ef657e48#64),(BF64.ofBitVec 0x5261e3de88dc6d7b#64),(BF64.ofBitVec 0x952f48f800fddf04#64),(BF64.ofBitVec 0x9d4f1a6ebb1920d0#64)]
theorem nineStep3 : joinNine nineRem2 ((twistNine nineLow 8).map (fun v => (BF64.ofBitVec 0x2d25c9d70dbbfb60#64)*v))=nineRem3++List.replicate 1 0 := by decide +kernel
def nineRem4 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0xabe6d8e0784ce5e9#64),(BF64.ofBitVec 0x62be6b18cc34838b#64),(BF64.ofBitVec 0x6542a19eb56e141d#64),(BF64.ofBitVec 0x603e999120534db6#64),(BF64.ofBitVec 0x807074e94dc3a220#64),(BF64.ofBitVec 0xa6033120e6ceaac7#64),(BF64.ofBitVec 0x16ee61817ff69229#64),(BF64.ofBitVec 0xa8b729ab92866b7e#64),(BF64.ofBitVec 0x62ec65445c07c094#64),(BF64.ofBitVec 0x76357ad31cba5cc1#64),(BF64.ofBitVec 0x4b85fe2ce6a45fb7#64)]
theorem nineStep4 : joinNine nineRem3 ((twistNine nineLow 7).map (fun v => (BF64.ofBitVec 0x1b49090c093c0b86#64)*v))=nineRem4++List.replicate 1 0 := by decide +kernel
def nineRem5 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x89ac285eb45d26d2#64),(BF64.ofBitVec 0x95ad6ebe3428c42#64),(BF64.ofBitVec 0x5965427565c253b0#64),(BF64.ofBitVec 0x93b5c0cb7a91210e#64),(BF64.ofBitVec 0x6fd8c98c45ca1fad#64),(BF64.ofBitVec 0xa9187be22f1abaf5#64),(BF64.ofBitVec 0x3abb3ceac934bd4f#64),(BF64.ofBitVec 0x29df61ea628983bd#64),(BF64.ofBitVec 0x7904f40966abbe74#64),(BF64.ofBitVec 0x763b71a5513e90de#64),(BF64.ofBitVec 0x1b6ac6c5388adf3d#64)]
theorem nineStep5 : joinNine nineRem4 ((twistNine nineLow 6).map (fun v => (BF64.ofBitVec 0x64f701d98920eab2#64)*v))=nineRem5++List.replicate 1 0 := by decide +kernel
def nineRem6 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x57ae11b595aedc48#64),(BF64.ofBitVec 0x8d57de31b88716c3#64),(BF64.ofBitVec 0x94419e90dd547d2#64),(BF64.ofBitVec 0xc24e4540a9abe476#64),(BF64.ofBitVec 0x8376fbfd2047fef#64),(BF64.ofBitVec 0xffb423a5e42ddb32#64),(BF64.ofBitVec 0x6ed6ba8298840f77#64),(BF64.ofBitVec 0xb02cfd4c6399512e#64),(BF64.ofBitVec 0x83de78968de7085d#64),(BF64.ofBitVec 0x9e42462d47d3ca70#64),(BF64.ofBitVec 0x1c512ab521064fb6#64)]
theorem nineStep6 : joinNine nineRem5 ((twistNine nineLow 5).map (fun v => (BF64.ofBitVec 0x41000f271dc555f2#64)*v))=nineRem6++List.replicate 1 0 := by decide +kernel
def nineRem7 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x5b97c47763182a81#64),(BF64.ofBitVec 0x1e1e822ff1c72495#64),(BF64.ofBitVec 0xd94a81908f928a88#64),(BF64.ofBitVec 0x46663fa4816747bb#64),(BF64.ofBitVec 0x5ecb7d912d087961#64),(BF64.ofBitVec 0x4bf630799faa2be2#64),(BF64.ofBitVec 0x42194aa8f3351f9d#64),(BF64.ofBitVec 0xb9a9fe897fe337e0#64),(BF64.ofBitVec 0x68490b109123afd8#64),(BF64.ofBitVec 0x9adf11f2aabdd4d8#64),(BF64.ofBitVec 0xc84aeb84c3f65812#64)]
theorem nineStep7 : joinNine nineRem6 ((twistNine nineLow 4).map (fun v => (BF64.ofBitVec 0x6b1998048871ff0d#64)*v))=nineRem7++List.replicate 1 0 := by decide +kernel
def nineRem8 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0x60b3545d0fa0453e#64),(BF64.ofBitVec 0x50e979b8938cb77b#64),(BF64.ofBitVec 0xe21f1e83ed1328ad#64),(BF64.ofBitVec 0xb237f4f94eaa6a05#64),(BF64.ofBitVec 0xd6084771714767e8#64),(BF64.ofBitVec 0x1d617ccae7c60799#64),(BF64.ofBitVec 0x439d4efb7c2f6394#64),(BF64.ofBitVec 0xa8cdc6509712c4d7#64),(BF64.ofBitVec 0xb84d2eb74661bd73#64),(BF64.ofBitVec 0x26f6e236dd9bd164#64),(BF64.ofBitVec 0xf7808dd2695679af#64)]
theorem nineStep8 : joinNine nineRem7 ((twistNine nineLow 3).map (fun v => (BF64.ofBitVec 0x4e3ec7cfb2da3150#64)*v))=nineRem8++List.replicate 1 0 := by decide +kernel
def nineRem9 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xe4eb500ca8e7e954#64),(BF64.ofBitVec 0xbe43601826ed6e6c#64),(BF64.ofBitVec 0x6b33b3dcb9b04d46#64),(BF64.ofBitVec 0x836736747b71a18e#64),(BF64.ofBitVec 0x78c975238f4950#64),(BF64.ofBitVec 0xb44c8c4905a81a0a#64),(BF64.ofBitVec 0xb87831d90df90c03#64),(BF64.ofBitVec 0x6b1f179568185f50#64),(BF64.ofBitVec 0x3cfcdf481f42baab#64),(BF64.ofBitVec 0xcc32e4bd098be1f9#64),(BF64.ofBitVec 0x7757bf383e74ecd3#64)]
theorem nineStep9 : joinNine nineRem8 ((twistNine nineLow 2).map (fun v => (BF64.ofBitVec 0xc0340c507a21d7ac#64)*v))=nineRem9++List.replicate 1 0 := by decide +kernel
def nineRem10 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0x98726a4add2a9ecc#64),(BF64.ofBitVec 0xba98efd40c64ca45#64),(BF64.ofBitVec 0x42eb21044adeeac6#64),(BF64.ofBitVec 0xbd410c59f252f7a0#64),(BF64.ofBitVec 0x1bbc51ece6b63b52#64),(BF64.ofBitVec 0x17a3492d43f4dd03#64),(BF64.ofBitVec 0x4bbed163e3b72da8#64),(BF64.ofBitVec 0xf93590b926b63ff9#64),(BF64.ofBitVec 0xca87f04623056a40#64),(BF64.ofBitVec 0x3c511ebf024ddaed#64)]
theorem nineStep10 : joinNine nineRem9 ((twistNine nineLow 1).map (fun v => (BF64.ofBitVec 0x3bba56fe570812f3#64)*v))=nineRem10++List.replicate 1 0 := by decide +kernel
def nineRem11 : List BF64 := [(BF64.ofBitVec 0xb7e6bf7035ec7a2d#64),(BF64.ofBitVec 0x1b652651a0ab57a5#64),(BF64.ofBitVec 0xc9eb70444e3e3414#64),(BF64.ofBitVec 0x4ca4585cd8a11c1#64),(BF64.ofBitVec 0xc5ae45508a4490d9#64),(BF64.ofBitVec 0x2fc3d29ff0f14296#64),(BF64.ofBitVec 0x1069c286db4d84b#64),(BF64.ofBitVec 0x353b85e97b6ad25#64),(BF64.ofBitVec 0xf714f0a2b0ecab86#64),(BF64.ofBitVec 0xe2b290daa456cc2b#64)]
theorem nineStep11 : joinNine nineRem10 ((twistNine nineLow 0).map (fun v => (BF64.ofBitVec 0x9053bbcab3121f96#64)*v))=nineRem11++List.replicate 1 0 := by decide +kernel
def nineRem12 : List BF64 := [(BF64.ofBitVec 0xd1a5130963a5418d#64),(BF64.ofBitVec 0xf90d3134c8699dcd#64),(BF64.ofBitVec 0x1fb836b20a1fc6c9#64),(BF64.ofBitVec 0xa7447d843bafd54a#64),(BF64.ofBitVec 0x674c07064e51d2d7#64),(BF64.ofBitVec 0x62f1b1f9c2244b41#64),(BF64.ofBitVec 0x6b1c45de92b94d9b#64),(BF64.ofBitVec 0x39e22d794f7d68a5#64),(BF64.ofBitVec 0xf42199d54cc78b0b#64),(BF64.ofBitVec 0x1f9ddabd9d988059#64)]
theorem nineStep12 : joinNine nineLow ((twistNine nineRem11 1).map (fun v => (BF64.ofBitVec 0xb0507fd912b103ac#64)*v))=nineRem12++List.replicate 1 0 := by decide +kernel
def nineRem13 : List BF64 := [(BF64.ofBitVec 0xa684451b9399194b#64),(BF64.ofBitVec 0x4d0adcc54ad7e71c#64),(BF64.ofBitVec 0x74ebf5f9e7f6b0a7#64),(BF64.ofBitVec 0x21fef6db045689c0#64),(BF64.ofBitVec 0x470a01a9dbeda74f#64),(BF64.ofBitVec 0x838a1462259fbe13#64),(BF64.ofBitVec 0x220f4fdc4ed6e1e5#64),(BF64.ofBitVec 0xac78eaa4007940bd#64),(BF64.ofBitVec 0xcc0d37a15aea5455#64)]
theorem nineStep13 : joinNine nineRem12 ((twistNine nineRem11 0).map (fun v => (BF64.ofBitVec 0x1f5129f3615f3fa5#64)*v))=nineRem13++List.replicate 1 0 := by decide +kernel
def nineRem14 : List BF64 := [(BF64.ofBitVec 0xb7e6bf7035ec7a2d#64),(BF64.ofBitVec 0x1cff557f2a593ced#64),(BF64.ofBitVec 0x59b45a92519eeab2#64),(BF64.ofBitVec 0x7c05e721c8d1d0de#64),(BF64.ofBitVec 0x920babef41c458bc#64),(BF64.ofBitVec 0x76a0c136aa94f0d7#64),(BF64.ofBitVec 0xba25fe94972e2bcb#64),(BF64.ofBitVec 0xcb11930bcb9f9526#64),(BF64.ofBitVec 0x76a09f96c5a1aac4#64)]
theorem nineStep14 : joinNine nineRem11 ((twistNine nineRem13 1).map (fun v => (BF64.ofBitVec 0x71dee830d90e09d7#64)*v))=nineRem14++List.replicate 1 0 := by decide +kernel
def nineRem15 : List BF64 := [(BF64.ofBitVec 0x2561e0492cb5014f#64),(BF64.ofBitVec 0xea72642911cb917a#64),(BF64.ofBitVec 0x308a885b9c12afc4#64),(BF64.ofBitVec 0x8ffd02f06d4c0d21#64),(BF64.ofBitVec 0x7ca55ad787d5a564#64),(BF64.ofBitVec 0x3181b46c6d7f822#64),(BF64.ofBitVec 0xaf99aa888f3ab19e#64),(BF64.ofBitVec 0xa58da9f4c86a2d51#64)]
theorem nineStep15 : joinNine nineRem14 ((twistNine nineRem13 0).map (fun v => (BF64.ofBitVec 0x537060f261d61e54#64)*v))=nineRem15++List.replicate 1 0 := by decide +kernel
def nineRem16 : List BF64 := [(BF64.ofBitVec 0xa684451b9399194b#64),(BF64.ofBitVec 0x2df98bd7d6502705#64),(BF64.ofBitVec 0x32a0f66132654d8a#64),(BF64.ofBitVec 0xe2d20c590d4d9d7e#64),(BF64.ofBitVec 0xaccc31790f6d1359#64),(BF64.ofBitVec 0x9eb83540755a76b5#64),(BF64.ofBitVec 0xdf3074792c3b9b2b#64),(BF64.ofBitVec 0x89869550d31b4e19#64)]
theorem nineStep16 : joinNine nineRem13 ((twistNine nineRem15 1).map (fun v => (BF64.ofBitVec 0xa1fcb73df88dc343#64)*v))=nineRem16++List.replicate 1 0 := by decide +kernel
def nineRem17 : List BF64 := [(BF64.ofBitVec 0xe97e73117645e596#64),(BF64.ofBitVec 0x5bcf8c948973f9a#64),(BF64.ofBitVec 0xd1970145a46ec584#64),(BF64.ofBitVec 0x58782fd9c39bcae2#64),(BF64.ofBitVec 0xbe9eb841d53a9bc1#64),(BF64.ofBitVec 0xb6edd57f46e1dfcd#64),(BF64.ofBitVec 0xc239e97db543eeab#64)]
theorem nineStep17 : joinNine nineRem16 ((twistNine nineRem15 0).map (fun v => (BF64.ofBitVec 0xe06e6dc6d9a64e75#64)*v))=nineRem17++List.replicate 1 0 := by decide +kernel
def nineRem18 : List BF64 := [(BF64.ofBitVec 0x2561e0492cb5014f#64),(BF64.ofBitVec 0x9430201e582c6ed4#64),(BF64.ofBitVec 0x52388b242880145a#64),(BF64.ofBitVec 0xb970cb02ca8c3fc6#64),(BF64.ofBitVec 0x8bd27a531ed932d2#64),(BF64.ofBitVec 0x7b939ed335a0607f#64),(BF64.ofBitVec 0x83922c916b2ab948#64)]
theorem nineStep18 : joinNine nineRem15 ((twistNine nineRem17 1).map (fun v => (BF64.ofBitVec 0x179e50a24d104141#64)*v))=nineRem18++List.replicate 1 0 := by decide +kernel
def nineRem19 : List BF64 := [(BF64.ofBitVec 0xbb55cc459a86f70f#64),(BF64.ofBitVec 0xd57a83dbecd5340c#64),(BF64.ofBitVec 0xcb6254550d6f531e#64),(BF64.ofBitVec 0xd216eb886c1f8740#64),(BF64.ofBitVec 0x39f058a996bf4c25#64),(BF64.ofBitVec 0xb1e5926407675f35#64)]
theorem nineStep19 : joinNine nineRem18 ((twistNine nineRem17 0).map (fun v => (BF64.ofBitVec 0x69b9d969711ac69c#64)*v))=nineRem19++List.replicate 1 0 := by decide +kernel
def nineRem20 : List BF64 := [(BF64.ofBitVec 0xe97e73117645e596#64),(BF64.ofBitVec 0x9e610a99a02850da#64),(BF64.ofBitVec 0x949ad7191a7d7a99#64),(BF64.ofBitVec 0x5e196da75e4d4e76#64),(BF64.ofBitVec 0x2e00440137ffc3e8#64),(BF64.ofBitVec 0x4f9b10b355536b12#64)]
theorem nineStep20 : joinNine nineRem17 ((twistNine nineRem19 1).map (fun v => (BF64.ofBitVec 0x3e547861650f4317#64)*v))=nineRem20++List.replicate 1 0 := by decide +kernel
def nineRem21 : List BF64 := [(BF64.ofBitVec 0x3a1c5335bb35b75f#64),(BF64.ofBitVec 0x529b2bd2f8002287#64),(BF64.ofBitVec 0x706c65e17918e5a9#64),(BF64.ofBitVec 0xbe99cb3fdd1b60d7#64),(BF64.ofBitVec 0x7c1a6bb23cbb492b#64)]
theorem nineStep21 : joinNine nineRem20 ((twistNine nineRem19 0).map (fun v => (BF64.ofBitVec 0x6acb109120a56b20#64)*v))=nineRem21++List.replicate 1 0 := by decide +kernel
def nineRem22 : List BF64 := [(BF64.ofBitVec 0xbb55cc459a86f70f#64),(BF64.ofBitVec 0x35b85ee11463264#64),(BF64.ofBitVec 0xb4edd5325cd84c33#64),(BF64.ofBitVec 0x901901e355ecc77d#64),(BF64.ofBitVec 0x71902496d0ccc34f#64)]
theorem nineStep22 : joinNine nineRem19 ((twistNine nineRem21 1).map (fun v => (BF64.ofBitVec 0x7c624fdc2b5ae2fc#64)*v))=nineRem22++List.replicate 1 0 := by decide +kernel
def nineRem23 : List BF64 := [(BF64.ofBitVec 0xca0bf0d02dbd7c78#64),(BF64.ofBitVec 0xa4f1020221e88696#64),(BF64.ofBitVec 0x88517d22368487fe#64),(BF64.ofBitVec 0x3062d2d1a61014fc#64)]
theorem nineStep23 : joinNine nineRem22 ((twistNine nineRem21 0).map (fun v => (BF64.ofBitVec 0xe8a347fbd30a47ed#64)*v))=nineRem23++List.replicate 1 0 := by decide +kernel
def nineRem24 : List BF64 := [(BF64.ofBitVec 0x3a1c5335bb35b75f#64),(BF64.ofBitVec 0x40df48dec636fa68#64),(BF64.ofBitVec 0x980069f1e3dabdd3#64),(BF64.ofBitVec 0x5a749531094f2e32#64)]
theorem nineStep24 : joinNine nineRem21 ((twistNine nineRem23 1).map (fun v => (BF64.ofBitVec 0x2c89b0896dac68a6#64)*v))=nineRem24++List.replicate 1 0 := by decide +kernel
def nineRem25 : List BF64 := [(BF64.ofBitVec 0x9ab3837741567914#64),(BF64.ofBitVec 0x6ba2cc5f03ad6dfb#64),(BF64.ofBitVec 0x64dbba54a146a37e#64)]
theorem nineStep25 : joinNine nineRem24 ((twistNine nineRem23 0).map (fun v => (BF64.ofBitVec 0xdf49777302307b3#64)*v))=nineRem25++List.replicate 1 0 := by decide +kernel
def nineRem26 : List BF64 := [(BF64.ofBitVec 0xca0bf0d02dbd7c78#64),(BF64.ofBitVec 0xd5032f3bf75c1ed7#64),(BF64.ofBitVec 0x93d13f0578373465#64)]
theorem nineStep26 : joinNine nineRem23 ((twistNine nineRem25 1).map (fun v => (BF64.ofBitVec 0x2fbbb20e46c57dd1#64)*v))=nineRem26++List.replicate 1 0 := by decide +kernel
def nineRem27 : List BF64 := [(BF64.ofBitVec 0xd67eee4cbee11300#64),(BF64.ofBitVec 0xeb0979de8c5cb5de#64)]
theorem nineStep27 : joinNine nineRem26 ((twistNine nineRem25 0).map (fun v => (BF64.ofBitVec 0x5523da5fc349f311#64)*v))=nineRem27++List.replicate 1 0 := by decide +kernel
def nineRem28 : List BF64 := [(BF64.ofBitVec 0x9ab3837741567914#64),(BF64.ofBitVec 0x5021f64d1c955ef9#64)]
theorem nineStep28 : joinNine nineRem25 ((twistNine nineRem27 1).map (fun v => (BF64.ofBitVec 0x3b444690ba4e52b4#64)*v))=nineRem28++List.replicate 1 0 := by decide +kernel
def nineRem29 : List BF64 := [(BF64.ofBitVec 0x65f4aebc9bac21ca#64)]
theorem nineStep29 : joinNine nineRem28 ((twistNine nineRem27 0).map (fun v => (BF64.ofBitVec 0x39b5a09e47f2c5c6#64)*v))=nineRem29++List.replicate 1 0 := by decide +kernel
def nineRem30 : List BF64 := [(BF64.ofBitVec 0xd67eee4cbee11300#64)]
theorem nineStep30 : joinNine nineRem27 ((twistNine nineRem29 1).map (fun v => (BF64.ofBitVec 0xfce65b8fc0ceaeda#64)*v))=nineRem30++List.replicate 1 0 := by decide +kernel
theorem nine_common_root {F : Type*} [Field F] [CharP F 2] (f : BF64 →+* F) (z : F)
    (hfull : lin f tab21 z=0) (hlow : lin f nineLow z=0) : z=0 := by
  have h0 := cancelNine f z _ _ _ _ _ _ nineStep0 hfull hlow
  have h1 := cancelNine f z _ _ _ _ _ _ nineStep1 h0 hlow
  have h2 := cancelNine f z _ _ _ _ _ _ nineStep2 h1 hlow
  have h3 := cancelNine f z _ _ _ _ _ _ nineStep3 h2 hlow
  have h4 := cancelNine f z _ _ _ _ _ _ nineStep4 h3 hlow
  have h5 := cancelNine f z _ _ _ _ _ _ nineStep5 h4 hlow
  have h6 := cancelNine f z _ _ _ _ _ _ nineStep6 h5 hlow
  have h7 := cancelNine f z _ _ _ _ _ _ nineStep7 h6 hlow
  have h8 := cancelNine f z _ _ _ _ _ _ nineStep8 h7 hlow
  have h9 := cancelNine f z _ _ _ _ _ _ nineStep9 h8 hlow
  have h10 := cancelNine f z _ _ _ _ _ _ nineStep10 h9 hlow
  have h11 := cancelNine f z _ _ _ _ _ _ nineStep11 h10 hlow
  have h12 := cancelNine f z _ _ _ _ _ _ nineStep12 hlow h11
  have h13 := cancelNine f z _ _ _ _ _ _ nineStep13 h12 h11
  have h14 := cancelNine f z _ _ _ _ _ _ nineStep14 h11 h13
  have h15 := cancelNine f z _ _ _ _ _ _ nineStep15 h14 h13
  have h16 := cancelNine f z _ _ _ _ _ _ nineStep16 h13 h15
  have h17 := cancelNine f z _ _ _ _ _ _ nineStep17 h16 h15
  have h18 := cancelNine f z _ _ _ _ _ _ nineStep18 h15 h17
  have h19 := cancelNine f z _ _ _ _ _ _ nineStep19 h18 h17
  have h20 := cancelNine f z _ _ _ _ _ _ nineStep20 h17 h19
  have h21 := cancelNine f z _ _ _ _ _ _ nineStep21 h20 h19
  have h22 := cancelNine f z _ _ _ _ _ _ nineStep22 h19 h21
  have h23 := cancelNine f z _ _ _ _ _ _ nineStep23 h22 h21
  have h24 := cancelNine f z _ _ _ _ _ _ nineStep24 h21 h23
  have h25 := cancelNine f z _ _ _ _ _ _ nineStep25 h24 h23
  have h26 := cancelNine f z _ _ _ _ _ _ nineStep26 h23 h25
  have h27 := cancelNine f z _ _ _ _ _ _ nineStep27 h26 h25
  have h28 := cancelNine f z _ _ _ _ _ _ nineStep28 h25 h27
  have h29 := cancelNine f z _ _ _ _ _ _ nineStep29 h28 h27
  have h30 := cancelNine f z _ _ _ _ _ _ nineStep30 h27 h29
  have last := h29
  change f (BF64.ofBitVec 0x65f4aebc9bac21ca#64)*z+0=0 at last
  rw [add_zero] at last
  exact (mul_eq_zero.mp last).resolve_left ((map_ne_zero f).mpr (by decide +kernel))
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
