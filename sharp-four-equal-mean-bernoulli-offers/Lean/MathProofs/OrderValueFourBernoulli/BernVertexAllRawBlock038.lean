import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100100011001000111 : BernAllVtxCert := (.vertex 343145471)
theorem AllVertexPart_r01100100011001000111 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨272678883688448,281474976710656⟩,⟨184717953466368,193514046488576⟩,⟨8796093022208,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011001000111 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011001000111
private def cert_AllVertexPart_r011001000110010010 : BernAllVtxCert := (.splitQ (.vertex 351534079) (.splitZ (.vertex 351532031) (.vertex 343143423)))
theorem AllVertexPart_r011001000110010010 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨263882790666240,272678883688448⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110010010 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110010010
private def cert_AllVertexPart_r0110010001100100110 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r0110010001100100110 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨272678883688448,281474976710656⟩,⟨175921860444160,184717953466368⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100110 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100110
private def cert_AllVertexPart_r0110010001100100111 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 351532031) (.splitQ (.vertex 351534079) (.vertex 343143423))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 343145471)))) (.vertex 343145471))
theorem AllVertexPart_r0110010001100100111 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨272678883688448,281474976710656⟩,⟨184717953466368,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100111 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100111
end FourBernoulliIntervals
