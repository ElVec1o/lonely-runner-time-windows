import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K052
noncomputable def t178_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨2,3,1⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨3,8,4⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨0,8,5⟩,⟨3,8,3⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨6,8,1⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨3,8,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,8,1⟩]
noncomputable def c0 : Cf := ⟨178, 36, 2, 1, 420, t178_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨178, 68, 2, 1, 420, t178_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def c2 : Cf := ⟨178, 132, 2, 1, 420, t178_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t179_1 : List Tri := [⟨2,3,1⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨6,8,2⟩,⟨2,8,5⟩,⟨3,8,4⟩,⟨2,6,3⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨3,8,3⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨6,8,1⟩,⟨3,8,2⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨2,6,1⟩,⟨3,8,1⟩,⟨2,8,1⟩]
noncomputable def c3 : Cf := ⟨179, 4, 2, 1, 60, t179_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t181_1 : List Tri := [⟨1,3,2⟩,⟨1,6,5⟩,⟨1,8,7⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨6,8,2⟩,⟨1,8,6⟩,⟨1,6,4⟩,⟨3,8,4⟩,⟨1,8,5⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨3,8,3⟩,⟨1,8,4⟩,⟨1,3,1⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨3,8,2⟩,⟨3,6,1⟩,⟨1,8,2⟩,⟨1,6,1⟩,⟨3,8,1⟩,⟨1,8,1⟩]
noncomputable def c4 : Cf := ⟨181, 2, 2, 1, 60, t181_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def c5 : Cf := ⟨181, 4, 2, 1, 60, t181_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def c6 : Cf := ⟨181, 8, 2, 1, 60, t181_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def c7 : Cf := ⟨181, 16, 2, 1, 60, t181_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨181, 32, 2, 1, 60, t181_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨181, 64, 2, 1, 60, t181_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def c10 : Cf := ⟨181, 128, 2, 1, 60, t181_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def t182_1 : List Tri := [⟨0,3,3⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨3,8,4⟩,⟨0,8,6⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨0,8,5⟩,⟨3,8,3⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨6,8,1⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨0,8,2⟩,⟨3,8,1⟩,⟨0,6,1⟩,⟨0,8,1⟩]
noncomputable def c11 : Cf := ⟨182, 2, 2, 1, 420, t182_1, []⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def c12 : Cf := ⟨182, 4, 2, 1, 420, t182_1, []⟩
theorem ok12 : CfOk c12 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk12 : checkCf SB SA c12 = true := by decide +kernel
noncomputable def c13 : Cf := ⟨182, 8, 2, 1, 420, t182_1, []⟩
theorem ok13 : CfOk c13 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk13 : checkCf SB SA c13 = true := by decide +kernel
noncomputable def c14 : Cf := ⟨182, 16, 2, 1, 420, t182_1, []⟩
theorem ok14 : CfOk c14 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk14 : checkCf SB SA c14 = true := by decide +kernel
noncomputable def c15 : Cf := ⟨182, 32, 2, 1, 420, t182_1, []⟩
theorem ok15 : CfOk c15 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk15 : checkCf SB SA c15 = true := by decide +kernel
noncomputable def c16 : Cf := ⟨182, 64, 2, 1, 420, t182_1, []⟩
theorem ok16 : CfOk c16 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk16 : checkCf SB SA c16 = true := by decide +kernel
noncomputable def c17 : Cf := ⟨182, 128, 2, 1, 420, t182_1, []⟩
theorem ok17 : CfOk c17 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk17 : checkCf SB SA c17 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13, chk14, chk15, chk16, chk17, trivial⟩
end J8.Run.K052
