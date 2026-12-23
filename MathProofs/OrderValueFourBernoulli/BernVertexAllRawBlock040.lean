import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001000110110000 : BernAllVtxCert := (.splitQ (.vertex 351534079) (.vertex 351532031))
theorem AllVertexPart_r011001000110110000 : eq4AllCover ⟨⟨17592186044416,26388279066624⟩,⟨263882790666240,272678883688448⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110110000 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110110000
private def cert_AllVertexPart_r011001000110110001 : BernAllVtxCert := (.splitQ (.vertex 351534079) (.splitZ (.splitE (.splitP (.splitQ (.vertex 351534079) (.splitZ (.vertex 351532031) (.vertex 343143423))) (.splitQ (.vertex 351534079) (.vertex 343145471))) (.vertex 351534079)) (.vertex 343145471)))
theorem AllVertexPart_r011001000110110001 : eq4AllCover ⟨⟨17592186044416,26388279066624⟩,⟨272678883688448,281474976710656⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110110001 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110110001
private def cert_AllVertexPart_r01100100011011001 : BernAllVtxCert := (.vertex 351534079)
theorem AllVertexPart_r01100100011011001 : eq4AllCover ⟨⟨26388279066624,35184372088832⟩,⟨263882790666240,281474976710656⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100011011001 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100011011001
private def cert_AllVertexPart_r0110010001101101 : BernAllVtxCert := (.splitE (.splitP (.vertex 351534079) .sym) (.splitP (.vertex 351534079) .sym))
theorem AllVertexPart_r0110010001101101 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨263882790666240,281474976710656⟩,⟨175921860444160,193514046488576⟩,⟨17592186044416,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010001101101 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010001101101
private def cert_AllVertexPart_r011001000110111 : BernAllVtxCert := (.vertex 343143423)
theorem AllVertexPart_r011001000110111 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨263882790666240,281474976710656⟩,⟨193514046488576,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000110111 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000110111
end FourBernoulliIntervals
