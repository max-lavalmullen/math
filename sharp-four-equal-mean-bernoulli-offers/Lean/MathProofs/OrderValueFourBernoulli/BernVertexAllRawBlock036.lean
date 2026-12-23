import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100100011000001 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.vertex 351534079)) (.vertex 351534079)) (.vertex 351534079)) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031)))
theorem AllVertexPart_r01100100011000001 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨246290604621824,263882790666240⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011000001 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011000001
private def cert_AllVertexPart_r0110010001100001 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r0110010001100001 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨246290604621824,263882790666240⟩,⟨175921860444160,193514046488576⟩,⟨17592186044416,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100001 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100001
private def cert_AllVertexPart_r011001000110001 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r011001000110001 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨246290604621824,263882790666240⟩,⟨193514046488576,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110001 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110001
private def cert_AllVertexPart_r011001000110010000 : BernAllVtxCert := (.splitQ (.vertex 351534079) (.vertex 351532031))
theorem AllVertexPart_r011001000110010000 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨263882790666240,272678883688448⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110010000 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110010000
private def cert_AllVertexPart_r0110010001100100010 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r0110010001100100010 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨272678883688448,281474976710656⟩,⟨175921860444160,184717953466368⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100010 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100010
private def cert_AllVertexPart_r0110010001100100011000 : BernAllVtxCert := (.splitQ (.vertex 351532031) (.vertex 343143423))
theorem AllVertexPart_r0110010001100100011000 : eq4AllCover ⟨⟨0,4398046511104⟩,⟨272678883688448,277076930199552⟩,⟨184717953466368,193514046488576⟩,⟨0,8796093022208⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001100100011000 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001100100011000
end FourBernoulliIntervals
