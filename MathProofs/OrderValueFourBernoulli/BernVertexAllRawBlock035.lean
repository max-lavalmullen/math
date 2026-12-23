import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001000110000001000 : BernAllVtxCert := (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.splitZ (.splitE (.splitP (.vertex 351532031) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.vertex 351534079)) (.vertex 351534079))))
theorem AllVertexPart_r011001000110000001000 : eq4AllCover ⟨⟨0,4398046511104⟩,⟨255086697644032,263882790666240⟩,⟨175921860444160,184717953466368⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110000001000 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110000001000
private def cert_AllVertexPart_r011001000110000001001 : BernAllVtxCert := (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.vertex 351534079))
theorem AllVertexPart_r011001000110000001001 : eq4AllCover ⟨⟨4398046511104,8796093022208⟩,⟨255086697644032,263882790666240⟩,⟨175921860444160,184717953466368⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110000001001 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110000001001
private def cert_AllVertexPart_r01100100011000000101 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r01100100011000000101 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨255086697644032,263882790666240⟩,⟨175921860444160,184717953466368⟩,⟨8796093022208,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011000000101 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011000000101
private def cert_AllVertexPart_r0110010001100000011 : BernAllVtxCert := (.vertex 351532031)
theorem AllVertexPart_r0110010001100000011 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨255086697644032,263882790666240⟩,⟨184717953466368,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100000011 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100000011
end FourBernoulliIntervals
