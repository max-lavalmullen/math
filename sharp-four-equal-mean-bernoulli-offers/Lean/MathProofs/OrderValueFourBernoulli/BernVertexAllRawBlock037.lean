import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0110010001100100011001000 : BernAllVtxCert := (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 343145471)))
theorem AllVertexPart_r0110010001100100011001000 : eq4AllCover ⟨⟨0,2199023255552⟩,⟨277076930199552,281474976710656⟩,⟨184717953466368,189115999977472⟩,⟨0,4398046511104⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100011001000 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100011001000
private def cert_AllVertexPart_r0110010001100100011001001 : BernAllVtxCert := (.splitP (.splitQ (.vertex 351534079) (.splitZ (.vertex 351532031) (.vertex 343143423))) (.splitQ (.vertex 351534079) (.vertex 343145471)))
theorem AllVertexPart_r0110010001100100011001001 : eq4AllCover ⟨⟨2199023255552,4398046511104⟩,⟨277076930199552,281474976710656⟩,⟨184717953466368,189115999977472⟩,⟨0,4398046511104⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100011001001 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100011001001
private def cert_AllVertexPart_r011001000110010001100101 : BernAllVtxCert := (.vertex 343145471)
theorem AllVertexPart_r011001000110010001100101 : eq4AllCover ⟨⟨0,4398046511104⟩,⟨277076930199552,281474976710656⟩,⟨184717953466368,189115999977472⟩,⟨4398046511104,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110010001100101 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110010001100101
private def cert_AllVertexPart_r01100100011001000110011 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r01100100011001000110011 : eq4AllCover ⟨⟨0,4398046511104⟩,⟨277076930199552,281474976710656⟩,⟨189115999977472,193514046488576⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011001000110011 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011001000110011
private def cert_AllVertexPart_r011001000110010001101 : BernAllVtxCert := (.splitP (.splitQ (.vertex 351532031) (.vertex 343143423)) (.splitQ (.splitZ (.vertex 351534079) (.vertex 343145471)) (.vertex 343143423)))
theorem AllVertexPart_r011001000110010001101 : eq4AllCover ⟨⟨4398046511104,8796093022208⟩,⟨272678883688448,281474976710656⟩,⟨184717953466368,193514046488576⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110010001101 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110010001101
end FourBernoulliIntervals
