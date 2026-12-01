import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K033
noncomputable def t490_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨2,4,2⟩,⟨0,4,3⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨2,4,1⟩,⟨0,4,1⟩]
noncomputable def c0 : Cf := ⟨490, 8, 1, 1, 6, t490_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inr ⟨rfl, 7, by decide +kernel⟩⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨490, 16, 1, 1, 6, t490_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inr ⟨rfl, 7, by decide +kernel⟩⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def c2 : Cf := ⟨490, 32, 1, 1, 6, t490_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inr ⟨rfl, 7, by decide +kernel⟩⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def c3 : Cf := ⟨490, 64, 1, 1, 6, t490_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inr ⟨rfl, 7, by decide +kernel⟩⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def c4 : Cf := ⟨490, 128, 1, 1, 6, t490_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inr ⟨rfl, 7, by decide +kernel⟩⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def t491_1 : List Tri := [⟨2,4,2⟩,⟨2,4,1⟩]
noncomputable def c5 : Cf := ⟨491, 0, 1, 1, 2, t491_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inr ⟨rfl, 2, by decide +kernel⟩⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def t493_1 : List Tri := [⟨1,4,3⟩,⟨1,4,2⟩,⟨1,4,1⟩]
noncomputable def c6 : Cf := ⟨493, 0, 1, 1, 2, t493_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inr ⟨rfl, 3, by decide +kernel⟩⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def t494_1 : List Tri := [⟨0,4,4⟩,⟨0,4,3⟩,⟨0,4,2⟩,⟨0,4,1⟩]
noncomputable def c7 : Cf := ⟨494, 0, 1, 1, 6, t494_1, [[8798239457600],[8798240506176],[8798241554752]]⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inr ⟨rfl, 3, by decide +kernel⟩⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def t498_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨2,3,1⟩,⟨0,3,2⟩,⟨0,2,1⟩,⟨0,3,1⟩]
noncomputable def c8 : Cf := ⟨498, 4, 1, 1, 2, t498_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inr ⟨rfl, 5, by decide +kernel⟩⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def t501_1 : List Tri := [⟨1,3,2⟩,⟨1,3,1⟩]
noncomputable def c9 : Cf := ⟨501, 0, 1, 1, 2, t501_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inr ⟨rfl, 2, by decide +kernel⟩⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def t502_1 : List Tri := [⟨0,3,3⟩,⟨0,3,2⟩,⟨0,3,1⟩]
noncomputable def c10 : Cf := ⟨502, 0, 1, 1, 2, t502_1, [[8798239457584],[8798240506160],[8798241554736]]⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inr ⟨rfl, 2, by decide +kernel⟩⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def t506_1 : List Tri := [⟨0,2,2⟩,⟨0,2,1⟩]
noncomputable def c11 : Cf := ⟨506, 0, 1, 1, 2, t506_1, [[8798239457568],[8798240506144],[8798241554720]]⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inr ⟨rfl, 1, by decide +kernel⟩⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, trivial⟩
end J8.Run.K033
